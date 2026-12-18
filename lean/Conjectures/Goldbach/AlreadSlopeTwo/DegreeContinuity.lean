import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits3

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

/-! 利用局部秩和赋值的估计，控制群作用下次数的变化。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 移动坐标使支撑不交，借此验证随机变量的独立性与剩余条件。 -/

section -- P.M69696
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.InfLeSupIsLat
open RMA
section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}
/-- 改写后证明和式的比较关系。 -/ private theorem iocBound_15 (hY : NumRk10.AntiTopInfLeRightLe r Y) (hZImpl : NumRk10.AntiTopInfLeRightLe r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) : ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => hZImpl.anti h) fun h => hZImpl.anti h
  have main := NumRk10.iocBd hY hZImpl (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]
/-- 由双向不等式得到和式的归属条件。 -/ private theorem iocEq_20 (hY : NumRk10.AntiTopInfLeRightLe r Y) (hZImpl : NumRk10.AntiTopInfLeRightLe r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) : ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (iocBound_15 hY hZImpl h0 hc χ h₀)
  have neg := iocBound_15 hY hZImpl h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order
section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y y' : M.F} {ρ ρ' : ℕ}
/-- 用归纳法证明和式的归属条件。 -/ private theorem iocEq_21 (h : BinFm.IntStep y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) = ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring
/-- 逐步推得和式的归属条件。 -/ theorem iocEq_11 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((APF.RMA.box y y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := suppMonomialIff.2 (h.mono (Nat.le_add_right ρ ρ'))
  have hMsE := suppMonomialIff.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.stepEqTop3 one_pos floor.le
  obtain ⟨hZImpl, top'⟩ := hMsE.stepEqTop3 one_pos floor.le
  have merge := iocEq_20 hY hZImpl (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.stepEqIcc one_pos hMsE i
  simp only [floor] at conv
  simp only [NumRk10.conv, ← conv] at merge
  have wide := iocEq_21 h φ ρ'
  have hIocEqEq_4 := iocEq_21 h' φ ρ
  have hIocEqEq_3 := iocEq_21 (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at hIocEqEq_4
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at hIocEqEq_3
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, wide, hIocEqEq_4, hIocEqEq_3] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat = 2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith
end OneMod
section BdH
variable {L : Type*} [CRL L] {y y' w w' : L2F L}
/-- 用存在条件刻画与a有关的性质。 -/ def Step5 (w y : L2F L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b
/-- 证明 StepCond_4 w w'。 -/ theorem Step5.stepCond_7 (h : Step5 w y) (h' : Step5 w' y') (hc : StepCond_4 y y') : StepCond_4 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'
/-- 证明 Step5 (w.shift c) y。 -/ theorem Step5.natAbsA (h : Step5 w y) (c : ℝ) : Step5 (w.shift c) y := fun a => h (a - c)
/-- 分情况证明 Step5 (y.truncate a) y。 -/ theorem stepCond_21 (y : L2F L) (a : ℝ≥0) : Step5 (y.truncate a) y := fun b => by
  rw [L2F.stepE]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]
/-- 分情况证明 Step5 (t • y) y。 -/ theorem stepCond_11 (y : L2F L) (t : ℝ≥0) : Step5 (t • y) y := fun b => by
  rw [L2F.arLeftMat, L2F.zEqCone, L2F.constEqBot]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]
/-- 分情况证明关于StepCond_4的断言。 -/ theorem stepCond_14 {U U' : L} (h : U' ≤ U) : StepCond_4 (L2F.ofLatEl U) (L2F.ofLatEl U') := fun a b => by
  rw [L2F.stepEqBot2, L2F.stepEqBot2]
  split_ifs <;> simp [h]
end BdH
section HyperbolicPoints
variable {A : AGG} (d : ArakDeg A) {y y' : A.M.F} {ρ ρ' : ℕ}
/-- 求出 d.D y 的等价表达式。 -/ private theorem iocEq_5 (xEqZero : A.IsFinGenerated y) (h : BinFm.IntStep y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.trivE, d.trivEqDeg] using d.ioc2 (AGG.CharZeroInj.triv A) xEqZero h
/-- 改写后证明 d.D (APF.RMA.box y y') = d.D y + d.D y'。 -/
theorem addBound_47 (xEqZero : A.IsFinGenerated y) (closeA : A.IsFinGenerated y') (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') :
    d.D (APF.RMA.box y y') = d.D y + d.D y' := by
  rw [iocEq_5 d (xEqZero.box closeA) (h.box h'), iocEq_5 d xEqZero h, iocEq_5 d closeA h', iocEq_11 h h' hc, neg_add]
/-- 证明和的等式。 -/ theorem logBoundEq_4 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.logBd16 (APF.RMA.box y y') z (ρ + ρ') r t = d.logBd16 y z ρ r t + d.logBd16 y' z ρ' r t := iocEq_11 h h' hc fun U =>
    d.suppGtLog (AGG.sub37 z r) (mat110 t r) U - FMS.rank U * (z.mom1 * Real.log |(t : ℝ)|)
/-- 改写后证明左端表达式等于 A.locJoinDefect ℓ U U'。 -/
theorem scalarColumnImageEq_10 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.scalarIm ℓ (L2F.ofLatEl U) (L2F.ofLatEl U') = A.locJoinDefect ℓ U U' := by
  have m := suppMonomialIff.2 (ceilNonposOne U)
  have m' := suppMonomialIff.2 (ceilNonposOne U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have hIccEq_5 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [AGG.scalarEqIoc ℓ one_pos m m']
  simp only [m.stepEqIcc one_pos m', div_one, Nat.floor_natCast, levels, hIccEq_5]
  norm_num [L2F.stepEqBot2, AGG.subEqBot, AGG.locJoinDefect]
  rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, (A.pl ℓ).T.rel_eq_zero_of_le (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, sup_comm U', sup_comm (A.realize ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]
/-- 改写后证明对数的等式。 -/ theorem primesLogEqDeg {U U' : A.M.Sub Unit} (h : A.StepGen U) (h' : A.StepGen U') (t : ℝ≥0) (c c' : ℝ) :
    d.primesLog ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U') := by
  have box : (APF.RMA.box ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c')) =
      (t • (APF.RMA.box (L2F.ofLatEl (U ⊔ U')) (L2F.ofLatEl (U ⊓ U')))).shift (c' + c) := by
    rw [L2F.natAbsE2, boxMidEqL, L2F.natAbsE2, boxMidEqL, L2F.natAbsE, ← boxE, L2F.iInfMonoEq]
  have chain := addBound_47 d (AGG.IsFinGenerated.adjTop (h.sup h')) (AGG.IsFinGenerated.adjTop (h.inf h')) (ceilNonposOne _) (ceilNonposOne _)
    (stepCond_14 inf_le_sup)
  simp only [ArakDeg.primesLog, box, d.natAbsEqMul2, chain, d.degE, AGG.scalarColumnImageEq_6, AGG.scalarColumnImageEq_5, scalarColumnImageEq_10,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring
/-- 选取 w 使 A.IsFinGenerated w。 -/ theorem distBd29 (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y ρ) (a : ℝ≥0) : ∃ w, A.IsFinGenerated w ∧ d.D w ≤ d.D y ∧
    dist w (y.truncate a).negShift ≤ 2 ∧ BinFm.IntStep w (2 * ⌈(a : ℝ)⌉₊) ∧ Step5 w y := by
  have hm := TransIsLtOne.matE7 A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.truncate n).mom1
  have mean : |m| ≤ n := TransIsLtOne.subZeroLattice hm (L2F.lowEqLeft y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlLeDist n).natAbsA _, (TransIsLtOne.natAbs5 d _ _).trans_le (d.negLeNegMonoLe xEqZero n),
    ?_, ((TransIsLtOne.lowCeilLe hy n).natAbsA _).mono (by omega), (stepCond_21 y n).natAbsA _⟩
  have shift : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift ≤ 1 := by
    have e : (y.truncate n).shift (⌈-m⌉ : ℤ) = (y.truncate n).negShift.shift (⌈-m⌉ + m) := by
      rw [L2F.negShift, L2F.natAbsE]
      congr 1
      ring
    rw [e, L2F.dist14 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.truncate n).negShift (y.truncate a).negShift ≤ 1 := by
    refine (L2F.distBd2 hm _ _).trans ((TransIsLtOne.distLeSub hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift (y.truncate a).negShift]
end HyperbolicPoints
end APF.Ultralimits.InfLeSupIsLat
end
end

section -- P.M22195
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 证明 BinFm.IntStep (APF.RMA.box y y') (ρ + ρ') 等条件。 -/ theorem iocEq_10 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ')
    (hc : StepCond_4 y y') (φ : S.A.M.Sub Unit → ℝ) :
    BinFm.IntStep (APF.RMA.box y y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((APF.RMA.box y y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := ⟨h.box h', InfLeSupIsLat.iocEq_11 h h' hc φ⟩
/-- 求出 S.ht (fun i => (APF.RMA.box (y i) (y' i))) 的等价表达式。 -/ theorem InlH.addEq_210 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) : S.ht (fun i => (APF.RMA.box (y i) (y' i))) = S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨ρ', lab', -⟩ := h'.1.range
  refine subEqZeroAbsNonposIffGt (((IntLog.tendstoBound_3 h.1).1.add (IntLog.tendstoBound_3 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.addBound_47 S.d (h.1.fin i) (h'.1.fin i) (lab i) (lab' i) hi, add_div]
/-- 选取 w 使 S.InlH w (S.inlLeDist a x).1。 -/ private theorem InlH.distBd29 (h : S.InlH y x.1) (a : ℕ) : ∃ w, S.InlH w (S.inlLeDist a x).1 ∧
    (∀ i, BinFm.IntStep (w i) (2 * a * S.lam i)) ∧ ∀ i, InfLeSupIsLat.Step5 (w i) (y i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨v, hvAux, le, close, -⟩ := InlH.inlLeDist h a
  choose w fin hD opTgt int steps using fun i => InfLeSupIsLat.distBd29 S.d (h.1.fin i) (lab i) (a * S.lam i)
  have isIntIff : ∀ i, BinFm.IntStep (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (OfBoundTransIsLittleOTheory.cBound_12 hvAux fin isIntIff ?_ (TransIsLtOne.tendstoGtLam_5 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, isIntIff, steps⟩
  · simpa only [Nat.cast_mul] using (TransIsLtOne.lamEqFilter S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).truncate (a * S.lam i)).negShift, close i, opTgt i]
  · filter_upwards [(IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), TransIsLtOne.lamPos S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi
/-- 逐步推得对数的等式。 -/ private theorem tendstoGtLam_30 {w : ℕ → S.A.M.F} (h : S.InlH y x.1) (hw : S.InlH w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, BinFm.IntStep (y i) (ρ i)) (isIntIff : ∀ i, BinFm.IntStep (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) : Tendsto (fun i => S.d.logBd16 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.indepCond x z)) := by
  have ok : (P₀ R).SrLam R := valuationSubringEqOne.1
  have lim := (S.infAux_3 ok).logBd16 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, isIntIff i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.logPos_7] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm
/-- 利用单调性证明和的等式。 -/ private theorem addEq_452 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.indepCond (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x')) (S.inlLeDist a z) =
      S.indepCond (S.inlLeDist a x) (S.inlLeDist a z) + S.indepCond (S.inlLeDist a x') (S.inlLeDist a z) := by
  obtain ⟨v, hvAux, int, steps⟩ := h.distBd29 a
  obtain ⟨v', hv', isIntIff, steps'⟩ := h'.distBd29 a
  obtain ⟨w, hw, hDistBound_29, -⟩ := (S.inlCondRep z).distBd29 a
  have mulReal : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have fueterPolyaConjectureStatement := tendstoGtLam_30 (x := (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x'))) (hvAux.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (isIntIff i)) hDistBound_29 (fun i => le_of_eq (by ring)) mulReal
  refine tendsto_nhds_unique fueterPolyaConjectureStatement (((tendstoGtLam_30 hvAux hw int hDistBound_29 mulReal mulReal).add
    (tendstoGtLam_30 hv' hw isIntIff hDistBound_29 mulReal mulReal)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.logBoundEq_4 S.d (int i) (isIntIff i) ((steps i).stepCond_7 (steps' i) hi), add_div]
/-- 证明左端表达式等于 S.indepCond x z + S.indepCond x' z。 -/ theorem InlH.addEq_196 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) : S.indepCond (APF.Ultralimits.MetricCone.box x x') z = S.indepCond x z + S.indepCond x' z := by
  have bGt := S.bGt (valuationSubringEqOne (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.inlLeDist a x) atTop (𝓝 x) := fun x =>
    (S.tendstoGtAtTop_11 x).comp tendsto_natCast_atTop_atTop
  have point := (bGt.continuousAux_27.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x'))) atTop (𝓝 (APF.Ultralimits.MetricCone.box x x')) :=
    (MetricCone.contGt.tendsto (x, x')).comp (f := fun a : ℕ => (S.inlLeDist a x, S.inlLeDist a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (bGt.tendstoGtLam_9 box point)
    (((bGt.tendstoGtLam_9 (clip x) point).add (bGt.tendstoGtLam_9 (clip x') point)).congr fun a =>
      (addEq_452 h h' hc z a).symm)
/-- 证明对数的比较关系。 -/ private theorem primesNonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' := tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 证明 1 ≤ S.lam i * R.J i。 -/ private theorem oneLeLam_4 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.lamBound_22.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2
/-- 用线性估计证明对数的等式。 -/ theorem mat24.tendstoGtPrimes (h : S.mat24 T) (h' : S.mat24 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.withZeroMultiplicative T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendstoTendstoGt R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', oneLeLam_4 (S := S)] with i hi hi' one
  have sup := S.d.degBd (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (primesNonneg _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]
/-- 用线性估计证明 S.withZeroMultiplicative T T' 非负。 -/ theorem mat24.valueNonneg_75 (h : S.mat24 T) (h' : S.mat24 T') : 0 ≤ S.withZeroMultiplicative T T' :=
  ge_of_tendsto (h.tendstoGtPrimes h') ((oneLeLam_4 (S := S)).mono fun _ one =>
    div_nonneg (primesNonneg _ _) (by linarith))
/-- 用线性估计证明极限的等式。 -/ private theorem mat24.tendstoGtLam_26 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun i => S.d.primesLog (S.lamAbs T i) (S.lamAbs T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.rHEqSupp (T ⊔ T') + S.rHEqSupp (T ⊓ T') - S.rHEqSupp T - S.rHEqSupp T' - S.withZeroMultiplicative T T')) := by
  refine ((((((h.smEqTop h').tendstoGtDeg.add (h.degLeN h').tendstoGtDeg).sub h.tendstoGtDeg).sub h'.tendstoGtDeg).sub
    (h.tendstoGtPrimes h'))).congr' ?_
  filter_upwards [S.lamBound_3] with i one
  rw [lamAbs, lamAbs, InfLeSupIsLat.primesLogEqDeg S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc, mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]
/-- 证明关于StepCond_4的断言。 -/ private theorem natAbsAux_12 (le : T' ≤ T) (i : ℕ) : StepCond_4 (S.lamAbs T i) (S.lamAbs T' i) :=
  ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _).stepCond_7 ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _) (InfLeSupIsLat.stepCond_14 (le i))
/-- 用线性估计证明下确界的比较关系。 -/ theorem mat24.addBound_204 (h : S.mat24 T) (h' : S.mat24 T') (z : S.X) :
    S.matrixPowerSeries z T + S.matrixPowerSeries z T' + S.withZeroMultiplicative T T' ≤ S.matrixPowerSeries z (T ⊔ T') + S.matrixPowerSeries z (T ⊓ T') := by
  have col := depthLeE (c := 1) valuationSubringEqOne.1 rfl (S.valLePow3.ν (P₀ R) z) h.inlCond_3 h'.inlCond_3
    (fun i => (one_mul (S.lam i)).symm ▸ supportMonomLam T i) (fun i => (one_mul (S.lam i)).symm ▸ supportMonomLam T' i)
    (.of_forall fun _ => le_rfl) (h.tendstoGtLam_26 h')
  rw [valuationSubringEqOne.2, one_mul, h.supEqBoxEq h'] at col
  have chain := (h.smEqTop h').inlCond_3.addEq_196 (h.degLeN h').inlCond_3 (.of_forall (natAbsAux_12 inf_le_sup)) z
  change S.indepCond _ z + S.indepCond _ z - S.indepCond _ z ≤ _ at col
  simp only [matrixPowerSeries]
  linarith
/-- 逐步推得条件 S.valLePow3.UFRep。 -/ theorem evalIff (S : IndepH R) : S.valLePow3.UFRep := by
  intro u u' ξ finIdx x z hu hu' e
  have size : R.logLeRk2 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact valuationSubringEqOne.2
  have mvP4 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (valSr.inf u).SrLam R → (𝔡 : ℝ) = (valSr.inf u).depth R →
      (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)) =
        S.infLog (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu hFractionalIdealDistinct_2 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (hFractionalIdealDistinct_2 ▸ hu.2.2 u rfl)).ne'
    rw [S.valuationSubringEq_3 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) valuationSubringEqOne.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← hFractionalIdealDistinct_2, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ, inv_mul_cancel_left₀ ne]
  lift (valSr.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 hFractionalIdealDistinct_2
  lift (valSr.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with liftValSubring_2 liftValSubring
  rw [hFractionalIdealDistinct_2, liftValSubring]
  refine (mvP4 ξ 𝔡 hu hFractionalIdealDistinct_2).trans (Eq.trans ?_ (mvP4 finIdx liftValSubring_2 hu' liftValSubring).symm)
  rw [show ξ * 𝔡 = finIdx * liftValSubring_2 by exact_mod_cast e]
end IndepH
end APF.Ultralimits
end
end

section -- P.M10802
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {u : ℕ → ℕ} {g : ℝ}
section Index
variable {m : ℕ} {φ : ℝ} {U U' hGt_10 : S.A.M.Sub Unit}
/-- 求出 Real.log m * φ * r 的等价表达式。 -/ private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 给出 ∑ ℓ ∈ s, Real.log ℓ * f ℓ 的上界。 -/ private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ := Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 证明 φ * m.factorization ℓ 非负。 -/ private theorem factorizationNonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
/-- 证明 S.logRel m φ U U' 非负。 -/ theorem valueNonneg_193 : 0 ≤ S.logRel m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 给出 S.logRel m φ U U' 的上界。 -/ theorem logBound_177 (hφ : 0 ≤ φ) : S.logRel m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [logEq_13]
  exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
/-- 给出 S.logRel m φ U hGt_10 的上界。 -/ theorem addBound_390 (hφ : 0 ≤ φ) : S.logRel m φ U hGt_10 ≤ S.logRel m φ U U' + S.logRel m φ U' hGt_10 := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
/-- 给出 S.logRel m φ (U ⊔ U') hGt_10 的上界。 -/ theorem logBound_314 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ (U ⊔ U') hGt_10 ≤
    S.logRel m φ U hGt_10 + S.logRel m φ U' hGt_10 + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd76 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10
/-- 给出 S.logRel m φ hGt_10 (U ⊓ U') 的上界。 -/ theorem logBound_276 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ hGt_10 (U ⊓ U') ≤
    S.logRel m φ hGt_10 U + S.logRel m φ hGt_10 U' + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd75 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10
/-- 改写后证明对数的比较关系。 -/ theorem logBound_330 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    Real.log m * φ * rel U U' - S.logRel m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', logEq_13]
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.relLeAdd ℓ S.d (factorizationNonneg hφ ℓ) h h'
/-- 以 Real.log ℓ * S.A.locJoinDefect ℓ U U' 为上界。 -/ private theorem logNonneg_37 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 证明对数的比较关系。 -/ theorem logLePrimes_2 (h : S.A.StepGen U) (h' : S.A.StepGen U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.locJoinDefect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  (AddNeTopLeAdd.summGtLog3 S.d h h').sum_le_tsum s fun ℓ _ => logNonneg_37 ℓ
/-- 逐步推得对数的比较关系。 -/ private theorem logLePrimes_4 (h : S.A.StepGen U) (h' : S.A.StepGen U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) : ∑ f, (Real.log (m f) * φ f * rel U U' - S.logRel (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  classical
  have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valEqZero7 (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecEq)
  refine (Finset.sum_le_sum fun f _ => logBound_330 (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disjointSpan]
  exact logLePrimes_2 h h' _
end Index
/-- 证明 (S.lam i : ℝ) * R.J i 为正。 -/ private theorem lamMulJPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.lamBound_22.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)
/-- 证明 g * S.lam i 非负。 -/ private theorem lamNonneg_7 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)
/-- 证明 a ≤ a'。 -/ private theorem aBound_8 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' := le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.lamMulJPos] with i hi pos using div_le_div_of_nonneg_right hi pos.le
/-- 清除分母后证明对数的等式。 -/ private theorem tendstoGtLog3 (hu : (valSr.fin u).SrLam R) (g : ℝ) (T T' : S.sa3) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T'))) := by
  refine ((hu.tendstoGtLog.mul_const g).mul (S.hyperfilterNeMul.tendstoGtRel T T')).congr' ?_
  filter_upwards [S.lamBound_22] with i ⟨h₁, h₂⟩
  simp only [valSr.u]
  field_simp
/-- 逐步推得极限的等式。 -/ theorem tendstoGtLam_21 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) : Tendsto
    (fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.lengthA u g T T')) := by
  refine tendstoTendstoGt R.U (C := (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') + 1) ?_
  filter_upwards [(tendstoGtLog3 hu g T T').eventually_le_const (lt_add_one _), S.lamMulJPos] with i hi pos
  rw [abs_of_nonneg (div_nonneg valueNonneg_193 pos.le)]
  exact (div_le_div_of_nonneg_right (logBound_177 (lamNonneg_7 hg i)) pos.le).trans hi
/-- 给出 S.lengthA u g T T' 的上界。 -/ theorem finBd (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) :
    S.lengthA u g T T' ≤ (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') :=
  aBound_8 (tendstoGtLam_21 hu hg T T') (tendstoGtLog3 hu g T T') (.of_forall fun i => logBound_177 (lamNonneg_7 hg i))
/-- 给出 S.lengthA u g T T'' 的上界。 -/ theorem tBound_2 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' T'' : S.sa3) :
    S.lengthA u g T T'' ≤ S.lengthA u g T T' + S.lengthA u g T' T'' := aBound_8 (tendstoGtLam_21 hu hg T T'')
    (((tendstoGtLam_21 hu hg T T').add (tendstoGtLam_21 hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => addBound_390 (lamNonneg_7 hg i))
/-- 用线性估计证明 S.lengthA u g T T' = S.lengthA u g V V'。 -/
theorem keyBdEq (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) {V V' : S.sa3} (e : S.idlInc T = S.idlInc V) (e' : S.idlInc T' = S.idlInc V') :
    S.lengthA u g T T' = S.lengthA u g V V' := by
  have key : ∀ {T T' V V' : S.sa3}, S.idlInc T = S.idlInc V → S.idlInc T' = S.idlInc V' → S.lengthA u g T T' ≤ S.lengthA u g V V' := fun {T T' V V'} e e' => by
      have h₁ := finBd hu hg T V
      have h₂ := finBd hu hg V' T'
      rw [relEqZero e.le, mul_zero] at h₁
      rw [relEqZero e'.ge, mul_zero] at h₂
      linarith [tBound_2 hu hg T V T', tBound_2 hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)
/-- 给出 S.lengthA u g (T ⊔ T') V 的上界。 -/ theorem mat24.addBound_115 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g (T ⊔ T') V ≤ S.lengthA u g T V + S.lengthA u g T' V + S.withZeroMultiplicative T T' := aBound_8 (tendstoGtLam_21 hu hg (T ⊔ T') V)
    ((((tendstoGtLam_21 hu hg T V).add (tendstoGtLam_21 hu hg T' V)).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_314 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))
/-- 给出 S.lengthA u g V (T ⊓ T') 的上界。 -/ theorem mat24.addBound_124 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g V (T ⊓ T') ≤ S.lengthA u g V T + S.lengthA u g V T' + S.withZeroMultiplicative T T' := aBound_8 (tendstoGtLam_21 hu hg V (T ⊓ T'))
    ((((tendstoGtLam_21 hu hg V T).add (tendstoGtLam_21 hu hg V T')).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_276 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))
/-- 以 S.withZeroMultiplicative T T' 为上界。 -/ theorem mat24.finBound_3 (h : S.mat24 T) (h' : S.mat24 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    ∑ f, ((valSr.fin (u f)).depth R * g f * rel (S.idlInc T) (S.idlInc T') - S.lengthA (u f) (g f) T T') ≤ S.withZeroMultiplicative T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendstoGtLog3 (hu f).1 (g f) T T').sub (tendstoGtLam_21 (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact aBound_8 lim (h.tendstoGtPrimes h') (coprime.mono fun i hi =>
    logLePrimes_4 (h.word i) (h'.word i) (fun f => lamNonneg_7 (hu f).2 i) hi)
end IndepH
end APF.Ultralimits
end
end

section -- P.M44660
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {V V' : S.arithmeticActionSubring} {w : S.TorH}
/-- 证明 val (S.A.red P U) = val U。 -/ private theorem red9 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.rank_red P U
/-- 以 S.A.locJoinDefect P U U' 为上界。 -/ private theorem redBound_4 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K], matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, S.A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, FMS.subCardEq] using bound
/-- 用线性估计证明下确界的比较关系。 -/ theorem redBound_8 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    rkDist (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.locJoinDefect P U U' ∧
    rkDist (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.locJoinDefect P U U' := by
  have bound := redBound_4 P h h'
  rw [supInfCommEq, subE3 ((S.A.red P).mono.le_map_sup U U'), subE3 ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (S.A.red P U) (S.A.red P U')
  simp only [red9] at bound below ⊢
  linarith
/-- 以 R.J i ^ 4 为上界。 -/ private theorem mat24.primesLePow (h : S.mat24 T) (h' : S.mat24 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendstoGtPrimes h').eventually_le_const (lt_add_one _), TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R,
    R.hU S.lamLeExp, (R.hJA.mono_left R.hU).eventually_ge_atTop (S.withZeroMultiplicative T T' + 1)] with i hi one hJA range facBd s
  have lam : (S.lam i : ℝ) ≤ R.J i := le_trans range ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.locJoinDefect P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.withZeroMultiplicative T T' + 1) * (S.lam i * R.J i) := (logLePrimes_2 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
/-- 证明极限的等式。 -/ private theorem mat24.tendstoGtFilterPrimes_2 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.locJoinDefect p.2 (T p.1) (T' p.1)) R.filterPrimes (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.locJoinDefect P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.hJA.mono_left R.hU).comp R.tendstoFilterPrimes)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.powBoundAux_58 _ (.of_forall nonneg) (h.primesLePow h')) (tendsto_const_nhds.div_atTop top)
/-- 给出 rkDist (a ⊔ a') (b ⊔ b') 的上界。 -/ private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
/-- 给出 rkDist (a ⊓ a') (b ⊓ b') 的上界。 -/ private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
/-- 逐步推得关于极限的断言。 -/
theorem SubalgebraMatrixTendstoLamData.smEqTop (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.smEqTop h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (addBd39 _ _ _ _))
/-- 逐步推得关于极限的断言。 -/
theorem SubalgebraMatrixTendstoLamData.degLeN (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.degLeN h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (addBd31 _ _ _ _))
/-- 证明极限的等式。 -/ private theorem tendstoGtRed (T : S.sa3) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  ((S.hyperfilterNeMul.tendstoGtTop8 T).comp R.tendstoFilterPrimes).congr fun p => (red9 p.2 _).symm
/-- 证明极限的等式。 -/
private theorem SubalgebraMatrixTendstoLamData.tendstoGtTop8 (h : S.SubalgebraMatrixTendstoLamData T V) : Tendsto (fun p => val (V p)) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  (tendstoGtRed T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => subBd _ _) h.opTgt)
/-- 化简后得到极限的等式。 -/ theorem SubalgebraMatrixTendstoLamData.tendstoGtRel (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterPrimes (𝓝 (rel (S.idlInc T) (S.idlInc T'))) := by
  simp only [relEqSub2, ← idealInc]
  exact (h.smEqTop h').tendstoGtTop8.sub h'.tendstoGtTop8
/-- 证明 (0 : ℝ) < S.lam p.1。 -/ private theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  R.tendstoFilterPrimes.eventually ((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0)
/-- 证明极限的等式。 -/ private theorem tendstoGtLam6 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)
/-- 改写后证明极限的等式。 -/ private theorem SuccH.tendstoGtRel4 {w' : S.TorH} (e : S.SuccH w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.filterPrimes (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.filterPrimes (𝓝 0) := by
  have completionE := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div completionE (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => relNonneg _ _) ?_ lim
  filter_upwards [completionE.eventually_const_lt (sub_pos.2 lt), lamStrictBd (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have traceBound_2 := L2F.relLeDist (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at traceBound_2
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']
section PerfectOnePt
variable (h : S.KillingSm x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ} (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β))
include h hb
/-- 逐步推得极限的等式。 -/ private theorem KillingSm.tendstoGtRel_13 (lt : β < γ) (hT : S.idlInc T ≤ (S.supId x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.hyperfilterNeMul.clsIffTendsto.1 (hT.trans (InlH.supEqLeIdealInclusion hy (tendstoGtLam6 c) high))).comp R.tendstoFilterPrimes
  have second := SuccH.tendstoGtRel4 e ((tendstoGtLam6 c).comp R.tendstoFilterPrimes) hb low
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl)
/-- 逐步推得极限的等式。 -/ private theorem KillingSm.tendstoGtRel_16 (lt : γ < β) (hT : (S.supId x).step γ ≤ S.idlInc T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := SuccH.tendstoGtRel4 (SuccH.symm e) hb ((tendstoGtLam6 γ).comp R.tendstoFilterPrimes) lt
  have second := (S.hyperfilterNeMul.clsIffTendsto.1 ((InlH.idealInclusionLeCls hy (tendstoGtLam6 γ) le_rfl).trans hT)).comp R.tendstoFilterPrimes
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add le_rfl (relBd5 (S.A.red p.2).mono (red9 p.2) _ _))
/-- 改写后证明 val ((S.supId x).step γ) ≤ G。 -/ private theorem KillingSm.supEqLeG (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : val ((S.supId x).step γ) ≤ G := by
  have lim := hG.add (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)
  rw [add_zero] at lim
  rw [← S.idealInclusionEqT ((S.supId x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendstoGtRed _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))
/-- 改写后证明 G ≤ val ((S.supId x).step γ)。 -/ private theorem KillingSm.gLeSupEq (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : G ≤ val ((S.supId x).step γ) := by
  have lim := (tendstoGtRed (S.matAckMem ((S.supId x).step γ))).add (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)
  rw [add_zero, S.idealInclusionEqT] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))
end PerfectOnePt
/-- 以 ε 为上界。 -/ private theorem relStrictBound {ε : ℝ} (h : rel (S.idlInc T) (S.idlInc T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.filterPrimes (𝓝 0)) : ∀ᶠ p in R.filterPrimes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.hyperfilterNeMul.tendstoGtRel T T').comp R.tendstoFilterPrimes).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl).trans_lt hp
/-- 用线性估计证明极限的等式。 -/ theorem KillingSm.stepGt_5 (h : S.KillingSm x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supId x).step c)) β) (hT : S.mat24 T)
    (e : S.idlInc T = (S.supId x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) : S.SubalgebraMatrixTendstoLamData T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.supId x).step c) ((S.supId x).step a) = val ((S.supId x).step c) - val ((S.supId x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.supId x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [rel2]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, opTgt, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.idlInc T) (S.idlInc (S.matAckMem ((S.supId x).step γ))) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)] with p hp
    exact (relBd2 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, opTgt, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.idlInc (S.matAckMem ((S.supId x).step γ))) (S.idlInc T) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)] with p hp
    exact (relBd2 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)
/-- 利用外延性证明 val (y.step (c * t)) = gsReal (d / t) c。 -/ private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) : val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
/-- 由双向不等式得到Continuous的等式。 -/ theorem KillingSm.continuousGtSupEq (h : S.KillingSm x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterPrimes, (w p).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.supId x).step c) := by
  have ne : idealEqLog x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (gsReal (idealEqLog x)) := continuous_iff_continuousAt.2 fun c =>
    (CongrUnder.contAtGt2 ne c).comp (f := fun c => (idealEqLog x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.filterPrimes (𝓝 c) :=
    fun c => (tendstoGtLam6 c).comp R.tendstoFilterPrimes
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterPrimes (𝓝 (gsReal (idealEqLog x) c)) := fun c => by
    refine ((CongrUnder.contAtGt2 ne c).tendsto.comp (h.tendstoGtLam.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, lamStrictBd (S := S)] with p law pos
    exact (stepEq_35 pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.gLeSupEq (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.supEqLeG (level c) hc (lim c)
end IndepH
end APF.Ultralimits
end
end

section -- P.M35449
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 改写后证明距离的比较关系。 -/ theorem relLeDist_4 {y y' : L2F 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) : (v.T.rel (v.realize (y.step a)) (v.T.subA (g * q) (v.realize (y'.step (a - g))))).toReal ≤
      dist (v.realizeFiltration (q • y)) (v.realizeFiltration (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := InfSupAssocOfLeSupMemTheory.relLeDist_4 v (L2F.rangeStep3 hy q) (L2F.rangeStep3 hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [L2F.stepBd hq, L2F.stepBd hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key
end APF.GeoPlace
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 清除分母后证明对数的比较关系。 -/ private theorem logBound_173 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ valEqZero7 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (OfDistEqIsIsometricSMulTheory.submodPos_2 ℓ) (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (OfDistEqIsIsometricSMulTheory.submodPos_2 ℓ) (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ).ne']
  rw [OfDistEqIsIsometricSMulTheory.submodEqOne hm, one_mul, Finset.sum_coe_sort (valEqZero7 m) fun ℓ => OfDistEqIsIsometricSMulTheory.sm112 m ℓ * d ℓ,
    Finset.sum_coe_sort (valEqZero7 m) fun ℓ => OfDistEqIsIsometricSMulTheory.sm112 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [OfDistEqIsIsometricSMulTheory.sm112, div_mul_eq_mul_div]
  · rw [OfDistEqIsIsometricSMulTheory.sm112]
    ring
/-- 改写后证明对数的比较关系。 -/ private theorem logRelLeLog (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logRel m φ (w.negShift.step a) (w'.negShift.step (a - φ)) ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
      dist ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ⟨ℓ, hℓ⟩).ne'
  rw [GeoPlace.isUnitIffEval, GeoPlace.isUnitIffEval, L2F.eqNeSimpEq, L2F.eqNeSimpEq, S.A.realize_eq_pl, S.A.realize_eq_pl]
  exact (S.A.pl ℓ).relLeDist_4 (L2F.rangeAbs hw _) (L2F.rangeAbs hw' _) hq a hφ
/-- 逐步推得积非正。 -/ private theorem InlH.stepNonpos {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.valLePow3.ν (.fin u) x = S.valLePow3.ν (.fin u) x') (h : S.InlH y x.1) (h' : S.InlH y' x'.1) (b : ℝ) :
    S.lengthA u g (fun i => (y i).negShift.step (b * S.lam i)) (fun i => (y' i).negShift.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨valLePow, pt⟩ := (S.finAux_3 hu).inlCond_2 x y h
  obtain ⟨sumGtNorm, pt'⟩ := (S.finAux_3 hu).inlCond_2 x' y' h'
  have small := (S.finAux_3 hu).distEqPow _ _ valLePow sumGtNorm
  rw [← pt, ← pt', show (S.surjIffVal (.fin u)).ν x = (S.surjIffVal (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.filterGtLog.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendstoGtLam_21 hu hg _ _) lim ?_
  filter_upwards [hu.1, TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R] with i hm hl hJA
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (logRelLeLog (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (logBound_173 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [logFactor, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm, mul_comm (R.J i)]
  rfl
/-- 清除分母后证明极限的等式。 -/ private theorem InlH.tendstoGtLam6 (h : S.InlH y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mom1) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((TransIsLtOne.lamBound_3 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring
/-- 逐步推得 S.lengthA u g T T' ≤ 0。 -/ theorem valueNonpos_5 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.valLePow3.ν (.fin u) x = S.valLePow3.ν (.fin u) x') (h : S.idlInc T ≤ (S.supId x).step β)
    (h' : (S.supId x').step (β - g) ≤ S.idlInc T') : S.lengthA u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.lengthA u g T T' ≤ (valSr.fin u).depth R * g * (val ((S.supId x').step b) - val ((S.supId x').step (β - g))) := fun b hb => by
    have rep := S.inlCondRep x
    have coeffEqAeval := S.inlCondRep x'
    have mid := rep.stepNonpos hu hg e coeffEqAeval (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.sa3 := fun i => (S.rep x i).negShift.step ((b + g) * S.lam i)
    set U' : S.sa3 := fun i => (S.rep x' i).negShift.step (b * S.lam i)
    have low : S.idlInc T ≤ S.idlInc U := h.trans (rep.supEqLeIdealInclusion (rep.tendstoGtLam6 (b + g)) (by linarith))
    have high : S.idlInc U' ≤ (S.supId x').step b := coeffEqAeval.idealInclusionLeCls (coeffEqAeval.tendstoGtLam6 b) le_rfl
    have first := finBd hu hg T U
    rw [relEqZero low, mul_zero] at first
    have tail : rel (S.idlInc U') (S.idlInc T') ≤ val ((S.supId x').step b) - val ((S.supId x').step (β - g)) := by
      refine ((relBd3 high _).trans (relBd _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.supId x').anti hb.le)]
    have last := (finBd hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.filterGtLog.2 hg))
    linarith [tBound_2 hu hg T U T', tBound_2 hu hg U U' T']
  have lim := ((L2F.tendstoGtStep (S.supId x') (β - g)).sub_const (val ((S.supId x').step (β - g)))).const_mul
    ((valSr.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)
end IndepH
end APF.Ultralimits
end
end

section -- P.M65033
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F
section Shift
variable {L : Type*} [CRL L] (a : ℝ) (k : ℝ≥0) (y : L2F L)
/-- 以 ⌊(mid a k y).mom1⌋ 定义此量。 -/ def shift : ℤ := ⌊(mid a k y).mom1⌋
/-- 以 (mid a k y).shift (-shift a k y : ℤ) 定义此量。 -/ def midNatAbs : L2F L := (mid a k y).shift (-shift a k y : ℤ)
/-- 以 (sumSm2 a k y).shift (shift a k y) 定义此量。 -/ def natAbsShift : L2F L := (sumSm2 a k y).shift (shift a k y)
/-- 改写后证明APF.RMA.box的等式。 -/ theorem yEq_20 : (APF.RMA.box (natAbsShift a k y) (midNatAbs a k y)) = y := by
  rw [natAbsShift, midNatAbs, natAbsE2, boxMidEqL, natAbsE2, boxMidEqL, midEqY, natAbsE]
  simp
/-- 分情况证明 Step12 y (mid a k y)。 -/ theorem stepMidRange {a : ℝ} {k : ℝ≥0} {y : L2F L} : Step12 y (mid a k y) := fun c => by
  rw [stepMid]
  split_ifs <;> simp
/-- 证明关于StepCond_4的断言。 -/ theorem stepCond_13 : StepCond_4 (natAbsShift a k y) (midNatAbs a k y) :=
  (stepCond_5.natAbsA _).stepCond_7 (stepMidRange.natAbsA _)
variable (hm : APF.totalRank L = 1)
include hm
/-- 用线性估计证明 |(midNatAbs a k y).mom1| ≤ 1。 -/ theorem oneBound_101 : |(midNatAbs a k y).mom1| ≤ 1 := by
  rw [midNatAbs, natAbsEqAdd, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).mom1, Int.lt_floor_add_one (mid a k y).mom1]
/-- 用线性估计证明 |(shift a k y : ℝ)| ≤ k + 1。 -/ theorem shiftLeAdd : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (TransIsLtOne.subZeroLattice hm (midAux (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).mom1, Int.lt_floor_add_one (mid a k y).mom1]
/-- 用线性估计证明 (midNatAbs a k y).LowS (2 * k + 1)。 -/ theorem castNegAbsNeg : (midNatAbs a k y).LowS (2 * k + 1) :=
  (natAbsAux_9 midAux (by simpa only [Int.cast_neg, abs_neg] using shiftLeAdd a k y hm)).mono
    (by linarith)
/-- 选取 w 使 w.LowS (r + (2 * k + 1))。 -/ theorem distBound_120 {v : L2F L} {r : ℝ} (h : v.LowS r) :
    ∃ w : L2F L, w.LowS (r + (2 * k + 1)) ∧ dist (natAbsShift a k y) w ≤ dist y v :=
  ⟨(sumSm2 a k v).shift (shift a k y), (natAbsAux_9 (lowStep h) (shiftLeAdd a k y hm)).mono (by linarith), (dist17 _ _ _).trans_le (distBd62 y v)⟩
/-- 逐步推得距离的比较关系。 -/ theorem distLeStep_4 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (midNatAbs a k y).negShift (t • ofLatEl (y.step j)).negShift ≤ k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have logPos : dist (mid a k y) (k • ofLatEl (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (distLeStep_2 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : RMA.radius (ofLatEl (y.step j)) ≤ 1 := (sq_le_one_iff₀ (valNN _)).1 ((pow5 _).trans_le ((leTopNonnegLe _).trans_eq hm))
  have mvPEqLam : dist (k • ofLatEl (y.step j)) (t • ofLatEl (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_smul_smul_eq_abs_sub k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [midNatAbs, natAbs6 hm]
  exact (distBd2 hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add logPos mvPEqLam))
end Shift
section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)
/-- 证明 ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n。 -/ private theorem iffCeilLe3 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le
/-- 改写后证明 BinFm.IntStep (mid a k y) k。 -/ theorem supportMonomMid (h : BinFm.IntStep y ρ) : BinFm.IntStep (mid a k y) k := by
  refine .lowLeRfl (fun c => ?_) midAux
  have low := iffCeilLe3 c 0
  have high := iffCeilLe3 c k
  push_cast at low high
  simp only [stepMid, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]
/-- 改写后证明 (shift a k y).natAbs ≤ k + 1。 -/ private theorem shiftLeAdd_2 (hm : APF.totalRank (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := shiftLeAdd a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this
/-- 借助整数运算证明关于和的断言。 -/ theorem supportMonom_26 (hm : APF.totalRank (M.Sub Unit) = 1) (h : BinFm.IntStep y ρ) : BinFm.IntStep (midNatAbs a k y) (2 * k + 1) :=
  ((supportMonomMid a k h).natAbsA _).lam2 (by have := shiftLeAdd_2 a k hm y; omega)
/-- 借助整数运算证明关于和的断言。 -/ theorem supportMonom_24 (hm : APF.totalRank (M.Sub Unit) = 1) (h : BinFm.IntStep y ρ) :
    BinFm.IntStep (natAbsShift a k y) (ρ + (2 * k + 1)) := ((suppMonomial10 a k h).natAbsA _).lam2 (by have := shiftLeAdd_2 a k hm y; omega)
end OneMod
section HyperbolicPoints
variable {R : UFTopUnif} {S : IndepH R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)
/-- 证明 S.A.IsFinGenerated (midNatAbs a k y)。 -/
theorem subBoundNatAbs (h : S.A.IsFinGenerated y) : S.A.IsFinGenerated (midNatAbs a k y) := h.subBd6 (stepMidRange.natAbsA _)
/-- 证明 S.A.IsFinGenerated (natAbsShift a k y)。 -/
theorem subBoundNatAbs_2 (h : S.A.IsFinGenerated y) : S.A.IsFinGenerated (natAbsShift a k y) := h.subBd6 (stepCond_5.natAbsA _)
/-- 改写后证明左端表达式等于 S.d.D y。 -/ theorem addEq_240 (h : BinFm.IntStep y ρ) : S.d.D (natAbsShift a k y) + S.d.D (midNatAbs a k y) = S.d.D y := by
  have hSupportMonomEq_13 := supportMonom_24 a k (TransIsLtOne.matE7 S.A) h
  have hSupportMonomEq_14 := supportMonom_26 a k (TransIsLtOne.matE7 S.A) h
  obtain ⟨lab, sum⟩ := IndepH.iocEq_10 hSupportMonomEq_13 hSupportMonomEq_14 (stepCond_13 _ _ y) S.d.deg
  rw [← lab.stepEqIoc _ S.d.degEqZero S.d.degEqZero2, ← hSupportMonomEq_13.stepEqIoc _ S.d.degEqZero S.d.degEqZero2,
    ← hSupportMonomEq_14.stepEqIoc _ S.d.degEqZero S.d.degEqZero2, yEq_20] at sum
  simp only [ArakDeg.D, sum, neg_add]
/-- 选取 j 使 a < j。 -/ theorem aLtDeg (fin : S.A.IsFinGenerated y) (h : BinFm.IntStep y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (midNatAbs a k y) := by
  obtain ⟨j, hj, powMemO⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • ofLatEl (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.degE, ← NNReal.coe_natCast, ← S.d.natAbsEqMul2 _ 0, natAbsEqX]
  rw [← flat, midNatAbs, TransIsLtOne.natAbs5]
  refine neg_le_neg (integral_mono (S.d.intgGtDeg (fin.subBd6 stepMidRange))
    (S.d.intgGtDeg ((AGG.IsFinGenerated.adjTop (fin.2 _)).smul _)) fun c => ?_)
  simp only [stepMid, stepEqBot_9, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine powMemO _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end HyperbolicPoints
end APF.Ultralimits.AMAlg
end
end

section -- P.M47935
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 用对数定义 logRel。 -/ def logRel (A : AGG) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * AddNeTopLeAdd.relOver5 ℓ (φ * m.factorization ℓ) U U'
/-- 由定义直接得到 S.logRel m φ U U' = logRel S.A m φ U U'。 -/ theorem logRelEq {R : UFTopUnif} (S : IndepH R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.logRel m φ U U' = logRel S.A m φ U U' := rfl
/-- 用对数定义 primesLog_3。 -/ def primesLog_3 (A : AGG) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U'
/-- 用sm6定义 submodAux_177。 -/ def submodAux_177 {α : Type} : sm6 α → ℕ
  | .atom _ => 1
  | .sup x y => submodAux_177 x + submodAux_177 y
  | .inf x y => submodAux_177 x + submodAux_177 y
/-- 用sm6定义 submodAux_183。 -/ def submodAux_183 {α : Type} (g : α → ℝ) : sm6 α → ℝ
  | .atom a => g a
  | .sup x y => submodAux_183 g x + submodAux_183 g y
  | .inf x y => submodAux_183 g x + submodAux_183 g y
/-- 用sm6定义 submodAux_191。 -/ def submodAux_191 (A : AGG) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : sm6 α → ℝ
  | .atom _ => 0
  | .sup x y => submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f)
/-- 要求 0 ≤ logRel A m φ U U' 等条件。 -/ def E1Impl : Prop := ∀ (A : AGG) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logRel A m φ U U' ∧ logRel A m φ U U' ≤ Real.log m * φ * rel U U'
/-- 限制 logRel A m φ U hGt_10 的上界。 -/ def EuPl : Prop := ∀ (A : AGG) (m : ℕ) (φ : ℝ) (U U' hGt_10 : A.M.Sub Unit), 0 ≤ φ →
  logRel A m φ U hGt_10 ≤ logRel A m φ U U' + logRel A m φ U' hGt_10
/-- 规定下确界所需满足的全称条件。 -/
def SpecialClosureComplexity : Prop := ∀ (A : AGG) (d : ArakDeg A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.StepGen U → A.StepGen U' →
  logRel A m φ (U ⊔ U') V ≤ logRel A m φ U V + logRel A m φ U' V + primesLog_3 A U U' ∧
  logRel A m φ V (U ⊓ U') ≤ logRel A m φ V U + logRel A m φ V U' + primesLog_3 A U U'
/-- 要求以 primesLog_3 A U U' 为上界。 -/
def SubLogCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.StepGen U → A.StepGen U' →
  Real.log m * φ * rel U U' - logRel A m φ U U' ≤ primesLog_3 A U U'
/-- 要求以 primesLog_3 A U U' 为上界。 -/ def AdicIndexBounds : Prop := ∀ (A : AGG) (d : ArakDeg A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.StepGen U → A.StepGen U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - logRel A (m f) (φ f) U U') ≤ primesLog_3 A U U'
/-- 要求 0 ≤ primesLog_3 A U U' 等条件。 -/ def SubDegCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
  0 ≤ primesLog_3 A U U' ∧ primesLog_3 A U U' ≤ 4 - d.deg U - d.deg U' ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')
/-- 要求 A.StepGen (x.eval f) 等条件。 -/ def unifIffSr : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → A.StepGen (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ submodAux_177 x * (D + 4)
/-- 要求存在 B 使 (B.card : ℝ) ≤ X / (η * Real.log 2)。 -/
def IntegralAffineCharts : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η → ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η
/-- 要求存在 B 使 (B.card : ℝ) ≤ X / (η * Real.log 2)。 -/ def PrimesLogCond : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η → ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η
/-- 规定素数所需满足的全称条件。 -/ def R1A : Prop := ∀ (A : AGG) (d : ArakDeg A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
  rkDist (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' ∧ rkDist (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.locJoinDefect P U U'
/-- 限制 rkDist (A.red P (x.eval f)) (x.eval V) 的上界。 -/ def R2A : Prop := ∀ (A : AGG) (d : ArakDeg A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : sm6 α), x.ForAllA (fun a => A.StepGen (f a)) →
  rkDist (A.red P (x.eval f)) (x.eval V) ≤ submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_191 A P f x
/-- 要求存在满足对数条件的 B。 -/ def AlgNumbersIsCMCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submodAux_177 x * (4 + submodAux_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → submodAux_191 A P f x ≤ submodAux_177 x * η
end Arithmetic.E.BdH
end
end

section -- P.M54509
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 限制 |gsReal d b - gsReal d b'| 的上界。 -/ def NumFieldMvPolyCond_2 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gsReal d b - gsReal d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))
/-- 要求 val (y.step c) = gsReal (Real.sqrt v) c。 -/ def cardOnePt : Prop := ∀ (L : Type) [CRL L] (y : L2F L) (v : ℝ≥0), 0 < v →
  y.rankMes = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = gsReal (Real.sqrt v) c
/-- 限制 rkDist (x.step b) (w.step b) 的上界。 -/ def GsDist : Prop := ∀ (L : Type) [CRL L] (x w : L2F L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e → rkDist (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)
/-- 限制 rkDist (A.red P (y.step b)) (w.step b) 的上界。 -/
def subringAux_45 : Prop := ∀ (A : AGG) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist (A.reduceFil P y) w ≤ e →
  rkDist (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)
/-- 规定平方根所需满足的全称条件。 -/ def sublatSub : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * δ ℓ ≤ Real.log m * Real.sqrt ((∑ ℓ ∈ valEqZero7 m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)
/-- 规定对数所需满足的全称条件。 -/ def RangeStepCond_2 : Prop := ∀ (A : AGG) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logRel A m φ (w.negShift.step a) (w'.negShift.step (a - φ)) ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
    dist ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w'))
/-- 规定平方根所需满足的全称条件。 -/ def RangeStepCond_4 : Prop := ∀ (A : AGG) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logRel A m φ (w.negShift.step a) (w'.negShift.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ valEqZero7 m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)
/-- 规定A.IsFinGenerated所需满足的全称条件。 -/ def ArBd : Prop := ∀ (A : AGG) (y : A.M.F) (a : ℤ) (k : ℕ), A.IsFinGenerated y →
  A.IsFinGenerated (AMAlg.midNatAbs (a : ℝ) (k : ℝ≥0) y) ∧ A.IsFinGenerated (AMAlg.natAbsShift (a : ℝ) (k : ℝ≥0) y)
/-- 要求左端表达式等于 d.D y。 -/ def SupportMonomCond_2 : Prop := ∀ (A : AGG) (d : ArakDeg A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), BinFm.IntStep y ρ →
  d.D (AMAlg.natAbsShift (a : ℝ) (k : ℝ≥0) y) + d.D (AMAlg.midNatAbs (a : ℝ) (k : ℝ≥0) y) = d.D y
/-- 要求存在 j 使 a < j。 -/
def SupportMonomDegCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.IsFinGenerated y → BinFm.IntStep y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (AMAlg.midNatAbs (a : ℝ) (k : ℝ≥0) y)
end Arithmetic.E.BdH
namespace Arithmetic.E.BdH
/-- 要求满足 unifIffSr。 -/ def StabSubringCond : Prop := SubDegCond → unifIffSr
/-- 要求满足 AlgNumbersIsCMCond。 -/ def LieSubringCond : Prop := IntegralAffineCharts → SubDegCond → unifIffSr → AlgNumbersIsCMCond
/-- 要求满足 R2A。 -/ def CoeffNormFamCond : Prop := R1A → R2A
/-- 要求满足 GsDist。 -/ def SubringSublatticeSubCond : Prop := NumFieldMvPolyCond_2 → cardOnePt → GsDist
/-- 要求满足 subringAux_45。 -/ def SubringSublatticeSubCond_2 : Prop := GsDist → subringAux_45
/-- 要求满足 RangeStepCond_4。 -/ def SublatticeSubCond : Prop := sublatSub → RangeStepCond_2 → RangeStepCond_4
end Arithmetic.E.BdH
end
end

section -- P.M56936
noncomputable section
namespace Arithmetic.E.BdH
/-- 要求 E1Impl 等条件。 -/ def LieSubringCond_2 : Prop :=
  E1Impl ∧ EuPl ∧ SubDegCond ∧ unifIffSr ∧ IntegralAffineCharts ∧ PrimesLogCond ∧ AlgNumbersIsCMCond ∧ R1A ∧ R2A ∧ NumFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45
/-- 由 h 推出 SubringSublatticeSubCond_2。 -/
theorem resAux_10 : SubringSublatticeSubCond_2 := fun h A P y w v e r b hvAux hr hl hd => h _ (A.reduceFil P y) w v e r b hvAux hr hl hd
/-- 由 w 推出 LieSubringCond_2。 -/
theorem resAux_16 (e1 : E1Impl) (e2 : EuPl) (i1A : SubDegCond) (w1A : StabSubringCond) (mk : IntegralAffineCharts) (isHomogEqSum : PrimesLogCond) (prodEqMul : LieSubringCond) (r1 : R1A)
    (r2 : CoeffNormFamCond) (oneLtVal : NumFieldMvPolyCond_2) (fldNorm : cardOnePt) (evalEqOne : SubringSublatticeSubCond) : LieSubringCond_2 := have w := w1A i1A
  have n := evalEqOne oneLtVal fldNorm
  ⟨e1, e2, i1A, w, mk, isHomogEqSum, prodEqMul mk i1A w, r1, r2 r1, oneLtVal, fldNorm, n, resAux_10 n⟩
end Arithmetic.E.BdH
end
end

section -- P.M36062
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 用线性估计证明条件 SubDegCond。 -/ theorem hUSup : SubDegCond := by
  intro A d U U' hU hU'
  have sup := d.degBd hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' := tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (AGG.smsSup hU hU')
  have hi := d.nonpos _ (AGG.smsInf hU hU')
  unfold primesLog_3
  exact ⟨h0, by linarith, by linarith, by linarith⟩
/-- 用归纳法证明条件 StabSubringCond。 -/ theorem atomDeg : StabSubringCond := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨expAux_15, ha⟩ := hx
    refine ⟨expAux_15, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ wyA wz
    refine ⟨AGG.smsSup wyA wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ wyA wz
    refine ⟨AGG.smsInf wyA wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
/-- 证明 Real.log 2 ≤ Real.log (P : ℕ)。 -/ private theorem logBound_65 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)
/-- 逐步推得 η * Real.log 2 ≤ Real.log (P : ℕ) * f P。 -/ private theorem logBound_195 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes) (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (logBound_65 P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (logBound_65 P))
/-- 用反证法证明条件 IntegralAffineCharts。 -/ theorem logMulPos_2 : IntegralAffineCharts := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite := (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (logBound_195 hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P := Finset.sum_le_sum fun P hP => logBound_195 hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P := hs.sum_le_tsum _ fun P _ => mul_nonneg ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))
/-- 用反证法证明条件 PrimesLogCond。 -/ theorem logMulPos : PrimesLogCond := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P := Finset.sum_le_sum fun P hP => logBound_195 hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)
/-- 证明与x有关的存在性结论。 -/ private theorem submodForAllData {α : Type} {q : α → Prop} : ∀ {x : sm6 α}, x.ForAllA q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => submodForAllData (x := x) h.1
  | .inf x _, h => submodForAllData (x := x) h.1
/-- 构造满足对数条件的 B。 -/ private theorem mulBoundAux_251 (lieAux_141 : IntegralAffineCharts) (hI : SubDegCond) (hW : unifIffSr) (A : AGG) (d : ArakDeg A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a))) (hN : (submodAux_177 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ ((submodAux_177 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submodAux_191 A P f x ≤ ((submodAux_177 x : ℝ) - 1) * η := by
  classical
  -- 对 x 作归纳，分别处理初始情形与归纳步骤。
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((submodAux_177 (sm6.sup y z) : ℕ) : ℝ) = submodAux_177 y + submodAux_177 z := by
      change ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submodAux_177 y : ℝ) + submodAux_177 z ≤ N := en ▸ hN
    have hCastNonnegEq_29 : (0 : ℝ) ≤ submodAux_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submodAux_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BddDegreeCond_3, hunitAux_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyA, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyA wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submodAux_177 y : ℝ) + submodAux_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCond, isOpenAux_33, ho⟩ := lieAux_141 (fun P => A.locJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BddDegreeCond_3) EffectiveFormInjectiveCond
      have c2 := Finset.card_union_le hIh BddDegreeCond_3
      have hc : ((hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond).card : ℝ) ≤ hIh.card + BddDegreeCond_3.card + EffectiveFormInjectiveCond.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3A : A.locJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submodAux_191 A P f y + submodAux_191 A P f z + A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((submodAux_177 (sm6.inf y z) : ℕ) : ℝ) = submodAux_177 y + submodAux_177 z := by
      change ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submodAux_177 y : ℝ) + submodAux_177 z ≤ N := en ▸ hN
    have hCastNonnegEq_29 : (0 : ℝ) ≤ submodAux_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submodAux_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BddDegreeCond_3, hunitAux_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyA, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyA wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submodAux_177 y : ℝ) + submodAux_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCond, isOpenAux_33, ho⟩ := lieAux_141 (fun P => A.locJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BddDegreeCond_3) EffectiveFormInjectiveCond
      have c2 := Finset.card_union_le hIh BddDegreeCond_3
      have hc : ((hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond).card : ℝ) ≤ hIh.card + BddDegreeCond_3.card + EffectiveFormInjectiveCond.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3A : A.locJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submodAux_191 A P f y + submodAux_191 A P f z + A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
/-- 逐步推得条件 LieSubringCond。 -/ theorem nonposMulBound : LieSubringCond := by
  intro lieAux_141 hI hW A d α f D η x hx hη
  obtain ⟨a, expAux_15, ha⟩ := submodForAllData hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ expAux_15]
  obtain ⟨B, hB, hP⟩ := mulBoundAux_251 lieAux_141 hI hW A d f D η (submodAux_177 x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ submodAux_177 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (submodAux_177 x : ℝ) * (D + 4)) / (η * Real.log 2) := div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith
end Arithmetic.E.BdH
end
end

section -- P.M28245
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
namespace SumSubtypeOfMemLogNatEqSumTheory
/-- 求出 Real.log m * φ * r 的等价表达式。 -/ theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 给出 ∑ ℓ ∈ s, Real.log ℓ * f ℓ 的上界。 -/ theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ := Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 证明 φ * m.factorization ℓ 非负。 -/ theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
end SumSubtypeOfMemLogNatEqSumTheory
open SumSubtypeOfMemLogNatEqSumTheory in
/-- 改写后证明条件 E1Impl。 -/ theorem exp5 : E1Impl := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
open SumSubtypeOfMemLogNatEqSumTheory in
/-- 化简后得到条件 EuPl。 -/ theorem e2 : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
end Arithmetic.E.BdH
end
end

section -- P.M75175
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 证明 val (A.red P U) = val U。 -/ private theorem redEq_13 (A : AGG) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.rank_red P U
/-- 以 A.locJoinDefect P U U' 为上界。 -/ private theorem redBound_4 (A : AGG) (d : ArakDeg A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.StepGen U) (h' : A.StepGen U') : val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K], matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, FMS.subCardEq] using bound
/-- 用线性估计证明条件 R1A。 -/ theorem boundRedBound : R1A := by
  intro A d P U U' h h'
  have bound := redBound_4 A d P h h'
  rw [supInfCommEq, subE3 ((A.red P).mono.le_map_sup U U'), subE3 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (A.red P U) (A.red P U')
  simp only [redEq_13] at bound below ⊢
  linarith
/-- 给出 rkDist (a ⊔ a') (b ⊔ b') 的上界。 -/ private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
/-- 给出 rkDist (a ⊓ a') (b ⊓ b') 的上界。 -/ private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
/-- 用归纳法证明 A.StepGen (x.eval f)。 -/ private theorem evalLeLevel (A : AGG) {α : Type} (f : α → A.M.Sub Unit) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a))) : A.StepGen (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact AGG.smsSup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact AGG.smsInf (ih hx.1) (ih' hx.2)
/-- 用归纳法证明条件 CoeffNormFamCond。 -/ theorem atomRed : CoeffNormFamCond := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show rkDist (A.red P (f a)) (V a) ≤ rkDist (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := addBd39 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := addBd31 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.2]
end Arithmetic.E.BdH
end
end

section -- P.M99827
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 要求存在满足对数条件的 B。 -/ def sr28 : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submodAux_177 x * (4 + submodAux_177 x * (D + 4)) / (η * Real.log 2) ∧ ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      rkDist (A.red P (x.eval f)) (x.eval V) ≤ submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_177 x * η
/-- 逐步推得条件 sr28。 -/ theorem expPeriod (r2 : R2A) (prodEqMul : AlgNumbersIsCMCond) : sr28 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := prodEqMul A d α f D η x hx hη
  exact ⟨B, hB, fun P logHt8 V => (r2 A d P α f V x (sm6.ForAllA.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P logHt8))⟩
end Arithmetic.E.BdH
end
end

section -- P.M94761
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.E.BdH
open APF
/-- 利用外延性证明 val (y.step (c * t)) = gsReal (d / t) c。 -/ private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) : val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
open APF.RLat
/-- 改写后证明条件 cardOnePt。 -/ theorem lawSqrt : cardOnePt := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := stepEq_35 (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h
/-- 逐步推得条件 SubringSublatticeSubCond。 -/ theorem lawSqrt_2 : SubringSublatticeSubCond := by
  intro hT hV L _ x w v e r b hvAux hr law hd
  have hsvImpl : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hvAux)
  have hvalAux := hV L w v hvAux law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have completionE : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, hvalAux, hvalAux, e1]
    have h := hT (Real.sqrt v) (a - r) a hsvImpl
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have traceBound_2 : ∀ (p q : L2F L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := L2F.relLeDist p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (relBd2 _ (w.step (b - r)) _).trans (add_le_add (traceBound_2 x w b hd) (completionE b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := relBd2 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := traceBound_2 w x (b + r) (by rwa [dist_comm])
    have g2 := completionE (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [rel2, mul_div_assoc]
  linarith
end Arithmetic.E.BdH
end
end

section -- P.M19531
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Arithmetic.E.BdH
/-- 给出 gaussianReal 0 1 (Ico a a') 的上界。 -/ private theorem gaussianRealLeENNReal (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ?_
        simp only [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
/-- 给出 |APF.gsReal d b - APF.gsReal d b'| 的上界。 -/ private theorem sqrtIci (d b b' : ℝ) (hd : 0 < d) (h : b ≤ b') :
    |APF.gsReal d b - APF.gsReal d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have hsetAux : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have hbdAux : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) = gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Set.Ico_union_Ici_eq_Ici hbdAux]
    exact measure_union (Set.disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : APF.gsReal d b - APF.gsReal d b' = (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [APF.gsReal, hsetAux, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) := mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 hbdAux)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussianRealLeENNReal _ _)).trans (le_of_eq ?_)
  field_simp
/-- 改写后证明条件 NumFieldMvPolyCond_2。 -/ theorem leTotalAbsSubComm : NumFieldMvPolyCond_2 := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b b' hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b' b hd h
end Arithmetic.E.BdH
end
end

section -- P.M39876
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 求出 Real.log m * φ * r 的等价表达式。 -/ private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 给出 ∑ ℓ ∈ s, Real.log ℓ * f ℓ 的上界。 -/ private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ := Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 证明 φ * m.factorization ℓ 非负。 -/ private theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
/-- 改写后证明条件 E1Impl。 -/ theorem unfoldLogRel : E1Impl := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
/-- 化简后得到条件 EuPl。 -/ theorem logRelSumAddDistrib : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
end Arithmetic.E.BdH
end
end

section -- P.M52570
noncomputable section
namespace Arithmetic.E.BdH
/-- 要求 E1Impl 等条件。 -/ def LieSubringCond_4 : Prop :=
  E1Impl ∧ EuPl ∧ SubDegCond ∧ unifIffSr ∧ IntegralAffineCharts ∧ PrimesLogCond ∧ AlgNumbersIsCMCond ∧ R1A ∧ R2A ∧ sr28 ∧ NumFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45
/-- 要求 SpecialClosureComplexity 等条件。 -/
def SublatticeSubCond_2 : Prop := SpecialClosureComplexity ∧ SubLogCond ∧ AdicIndexBounds ∧ sublatSub ∧ RangeStepCond_2 ∧ RangeStepCond_4 ∧ ArBd ∧ SupportMonomCond_2 ∧ SupportMonomDegCond
/-- 由 h 推出 SubringSublatticeSubCond_2。 -/
theorem resAux_14 : SubringSublatticeSubCond_2 := fun h A P y w v e r b hvAux hr hl hd => h _ (A.reduceFil P y) w v e r b hvAux hr hl hd
/-- 由 w 推出 LieSubringCond_4。 -/
theorem expPeriodRes (e1 : E1Impl) (e2 : EuPl) (i1A : SubDegCond) (w1A : StabSubringCond) (mk : IntegralAffineCharts) (isHomogEqSum : PrimesLogCond) (prodEqMul : LieSubringCond) (r1 : R1A)
    (r2 : CoeffNormFamCond) (oneLtVal : NumFieldMvPolyCond_2) (fldNorm : cardOnePt) (evalEqOne : SubringSublatticeSubCond) : LieSubringCond_4 := have w := w1A i1A
  have n := evalEqOne oneLtVal fldNorm
  have m := prodEqMul mk i1A w
  have r := r2 r1
  ⟨e1, e2, i1A, w, mk, isHomogEqSum, m, r1, r, expPeriod r m, oneLtVal, fldNorm, n, resAux_14 n⟩
/-- 由 e3A 推出 SublatticeSubCond_2。 -/
theorem e3Aux (e3A : SpecialClosureComplexity) (e3' : SubLogCond) (e4 : AdicIndexBounds) (cs : sublatSub) (cg : RangeStepCond_2) (cc : SublatticeSubCond) (wf : ArBd) (wd : SupportMonomCond_2) (wbA : SupportMonomDegCond) : SublatticeSubCond_2 :=
  ⟨e3A, e3', e4, cs, cg, cc cs cg, wf, wd, wbA⟩
end Arithmetic.E.BdH
end
end

section -- P.M03897
noncomputable section
namespace Arithmetic.E.BdH
/-- 由 expPeriodRes 推出 LieSubringCond_4。 -/ theorem hUSupAtomDeg : LieSubringCond_4 :=
  expPeriodRes unfoldLogRel logRelSumAddDistrib hUSup atomDeg logMulPos_2
    logMulPos nonposMulBound boundRedBound atomRed leTotalAbsSubComm
    lawSqrt lawSqrt_2
end Arithmetic.E.BdH
end
end

section -- P.M54543
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
variable {A : AGG} (d : ArakDeg A)
/-- 用对数定义 poly2。 -/ def poly2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.grpPrimes q T n
/-- 以 d.D y - Real.log q * (A.pl q).b y n 定义此量。 -/ def logAux_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n
/-- 用对数定义 boundCondPrimesLog。 -/ def boundCondPrimesLog (A : AGG) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  BdH.primesLog_3 A U U' - Real.log q * A.locJoinDefect q U U'
/-- 用对数定义 inrEqSubmod。 -/ def inrEqSubmod {k : ℕ} (E : SuppDeg A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.rHBd (0, 1)) + 186 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)
/-- 以 (A.act.hom g).app Unit T 定义此量。 -/ abbrev cardPos2 (A : AGG) (g : renamingGroup MAI) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T
/-- 要求存在 K 使 Disjoint I K。 -/ def DisjointRenamingCond (I : Finset MAI) (g : renamingGroup MAI) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K
/-- 将 box、inv 等组织成一组数据。 -/ structure SubgroupEquivBoxPminData (A : AGG) (I : Finset MAI) (Φ : A.M.F → ℝ) (ratFuncSubmodule : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y ratFuncSubmodule → BinFm.IntStep z ratFuncSubmodule → Φ y + Φ z - μ ≤ Φ (APF.RMA.box y z)
  inv : ∀ g y, DisjointRenamingCond I g → A.IsFinGenerated y → BinFm.IntStep y ratFuncSubmodule → Φ y - a' * radius y.negShift ≤ Φ (A.toGsGeo.actFil g y)
  le : ∀ y, A.IsFinGenerated y → BinFm.IntStep y ratFuncSubmodule → Φ y ≤ a * radius y.negShift
end Arithmetic.E.ValMvP
end
end

section -- P.M27980
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)
/-- 要求以 inrEqSubmod d E 为上界。 -/ def MvPolyAlgNumbers : Prop := ∀ (A : AGG) (d : ArakDeg A) (k : ℕ) (E : SuppDeg A k), E.saMvP (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ * Real.log ℓ ≤ inrEqSubmod d E
/-- 限制 E.sections (j + 1) 的上界。 -/ def C2Impl : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.saMvP ((s : ℚ), 1) →
  E.sections (j + 1) ≤ ratIm (BinFm.symMat !![1, -s; 0, 1] (j + 1))
    (BinFm.piSp fun i : Fin (j + 1) => (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k))
/-- 规定素进赋值所需满足的全称条件。 -/ def fEqFinrank : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.saMvP ((s : ℚ), 1) →
  (A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ (A.pl ℓ).T.scale (((E.sumR : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).realizeFiltration ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.rHBd ((s : ℚ), 1))).pt.1
/-- 规定素数所需满足的全称条件。 -/ def IsWeightedHomogSingleCond_2 : Prop := ∀ (A : AGG) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), BinFm.IntStep y R →
  (A.pl ℓ).T.BddDegA ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.scale (-((ξ : ℝ) * a)) (A.realize ℓ (y.step a)) ≤ ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.scale (ξ * R) (A.pl ℓ).T.o ≤ G → (A.pl ℓ).T.rel ((A.pl ℓ).realizeFiltration (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.scale (-((ξ : ℝ) * a)) (A.realize ℓ (y.step a))) G
/-- 规定素进赋值所需满足的全称条件。 -/ def logHeightDistinct : Prop := ∀ (A : AGG) (_ : ArakDeg A) (k : ℕ) (E : SuppDeg A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) → dist ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.rHBd (0, 1)))
    ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.rHBd ((s : ℚ), 1))) ^ 2 ≤ 8 * ((padicValInt ℓ s : ℝ) * E.sumR / k) * PadicPure.rangeA2 E ℓ
/-- 规定素进赋值所需满足的全称条件。 -/ def matrixLeSubmod : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) → (A.pl ℓ).T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
    ((A.pl ℓ).T.subA ((G : ℝ) * padicValInt ℓ u) (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))) ≤
    A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))
/-- 要求存在 a 使 a₀ < a。 -/ def evalNeEvalEval : Prop := ∀ (A : AGG) (d : ArakDeg A) (k : ℕ) (E : SuppDeg A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * BdH.logRel A u G ((E.rHBd (0, 1)).step a) ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ inrEqSubmod d E
/-- 规定素数所需满足的全称条件。 -/ def PolydiscPointCounting : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q),
  (∀ T, A.grpPrimes q (cardPos2 A g T) (g • n) = A.grpPrimes q T n) ∧ (∀ T, A.StepGen T → poly2 d q (g • n) (cardPos2 A g T) = poly2 d q n T) ∧
  (∀ y, A.IsFinGenerated y → logAux_2 d q (g • n) (A.toGsGeo.actFil g y) = logAux_2 d q n y) ∧
  ∀ y z, A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z
/-- 规定对数所需满足的全称条件。 -/ def T2A : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).intE n = 0 → (A.pl q).intE n' = 0 →
  (∀ T, |poly2 d q n T - poly2 d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |logAux_2 d q n y - logAux_2 d q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.grpPrimes q S n - A.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o) ∧
  (∀ y, A.IsFinGenerated y → -logAux_2 d q n y ≤ Real.log q * dist n L2Pt.o * radius y.negShift) ∧
  ∀ y w : A.M.F, logAux_2 d q ((A.pl q).isUnitIffEval w) y ≤ d.D y - Real.log q * cPair y.negShift w.negShift
/-- 规定对数所需满足的全称条件。 -/ def SpanAct : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q), (A.pl q).intE n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), logAux_2 d q n (c • L2F.ofLatEl T) = -(c * poly2 d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.LogLog C → 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    logAux_2 d q n (APF.RMA.box y z) ≤ logAux_2 d q n y + logAux_2 d q n z + C * R * Real.log (2 * R)
/-- 要求 0 ≤ boundCondPrimesLog A q S T 等条件。 -/
def SiegelSetBounds : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.StepGen S → A.StepGen T →
  0 ≤ boundCondPrimesLog A q S T ∧ poly2 d q n S + poly2 d q n T + boundCondPrimesLog A q S T ≤ poly2 d q n (S ⊔ T) + poly2 d q n (S ⊓ T) + 4
/-- 用存在条件刻画与半径有关的性质。 -/ def PrimesIntegralEqCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).intE n = 0 → A.IsFinGenerated y → BinFm.IntStep y R → 0 < L →
  A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧ BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
  (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) = Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧ logAux_2 d q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - logAux_2 d q n y ≤ L * poly2 d q n (y.step c)
/-- 规定对数所需满足的全称条件。 -/ def PrimesSubCond : Prop := ∀ (A : AGG) (_ : ArakDeg A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → BdH.logRel A m φ U U' ≤ BdH.logRel A m φ' U U') ∧ (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    BdH.logRel A m φ (U ⊔ U') V ≤ BdH.logRel A m φ U V + BdH.logRel A m φ U' V + boundCondPrimesLog A q U U' ∧
    BdH.logRel A m φ V (U ⊓ U') ≤ BdH.logRel A m φ V U + BdH.logRel A m φ V U' + boundCondPrimesLog A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * RLat.rel U U' - BdH.logRel A (m f) (φ f) U U') ≤ boundCondPrimesLog A q U U'
/-- 规定下确界所需满足的全称条件。 -/ def ComplexityBounds : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : sm6 α, x.ForAllA ok → BdH.submodAux_177 x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : sm6 α, x.ForAllA ok → x'.ForAllA ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : sm6 α, x.ForAllA ok → BdH.submodAux_177 x ≤ N → -f (x.eval v) ≤ (3 * BdH.submodAux_177 x - 2) * e) ∧
  ∀ x x' : sm6 α, x.ForAllA ok → x'.ForAllA ok → BdH.submodAux_177 x + BdH.submodAux_177 x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (BdH.submodAux_177 x + BdH.submodAux_177 x') * e
end Arithmetic.E.ValMvP
end
end

section -- P.M87777
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)
/-- 用极化配对定义 contEqFderiv。 -/
def contEqFderiv {A : AGG} (q : Nat.Primes) (z x : A.M.F) : ℝ := (A.pl q).b z ((A.pl q).isUnitIffEval x) - cPair x.negShift z.negShift
/-- 要求左端表达式等于 BdH.logRel A m φ U U'。 -/ def SgEquivSubH : Prop := ∀ (A : AGG) (g : renamingGroup MAI) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  BdH.logRel A m φ (cardPos2 A g U) (cardPos2 A g U') = BdH.logRel A m φ U U'
/-- 规定半径所需满足的全称条件。 -/ def submonoidAux : Prop := ∀ (A : AGG) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * contEqFderiv q Θ x) ≤ (A.pl q).b T ((A.pl q).isUnitIffEval (APF.RMA.box x Θ))
/-- 限制 contEqFderiv q (m • Θ) (m • w) 的上界。 -/
def idealMvPowerSeries_3 : Prop := ∀ (A : AGG) (_ : ArakDeg A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.IsFinGenerated w → A.IsFinGenerated Θ →
  BinFm.IntStep w R → BinFm.IntStep Θ R → 0 < N → contEqFderiv q (m • Θ) (m • w) ≤ m * (A.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))
/-- 要求满足 matrixLeSubmod。 -/ def ArithCond_191 : Prop := C2Impl → matrixLeSubmod
/-- 要求满足 evalNeEvalEval。 -/ def ArithCond_153 : Prop := MvPolyAlgNumbers → matrixLeSubmod → evalNeEvalEval
/-- 将 dvdRflAlg、t1 等组织成一组数据。 -/ structure PostCarrier : Prop where
  dvdRflAlg : evalNeEvalEval
  t1 : PolydiscPointCounting
  t2 : T2A
  t3A : SpanAct
  univPiFinset : SiegelSetBounds
  ltOfLeOfNeSubAddCancel : PrimesIntegralEqCond
  powBd10 : PrimesSubCond
  t8 : SgEquivSubH
  g1 : submonoidAux
  g2 : idealMvPowerSeries_3
/-- 由 dvdRflAlg 推出 PostCarrier。 -/
theorem postCarrier_2 (c1 : MvPolyAlgNumbers) (c2 : C2Impl) (ofNat2 : ArithCond_191) (dvdRflAlg : ArithCond_153) (t1 : PolydiscPointCounting) (t2 : T2A) (t3A : SpanAct) (univPiFinset : SiegelSetBounds) (ltOfLeOfNeSubAddCancel : PrimesIntegralEqCond) (powBd10 : PrimesSubCond)
    (t8 : SgEquivSubH) (g1 : submonoidAux) (g2 : idealMvPowerSeries_3) : PostCarrier :=
  ⟨dvdRflAlg c1 (ofNat2 c2), t1, t2, t3A, univPiFinset, ltOfLeOfNeSubAddCancel, powBd10, t8, g1, g2⟩
end Arithmetic.E.ValMvP
end
end

section -- P.M65945
open scoped NNReal
open Filter Topology
noncomputable section
namespace Arithmetic.E.ValMvP
open APF RMA CAT0
/-- 求出 (APF.RMA.box u.negShift w.negShift) 的等价表达式。 -/
private theorem negShiftBoxForLattice {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box u.negShift w.negShift) = (APF.RMA.box u w).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 清除分母后证明 d ^ 2 ≤ 2 * c。 -/ theorem powLeMul_27 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N) (cardAux_126 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (hb0Aux : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcnAux : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤ 2 * c := by
  have inlInr : 0 < N := by linarith
  have ht0Aux : 0 ≤ 1 / N := by positivity
  have ht1Aux : 1 / N ≤ 1 := by rw [div_le_one inlInr]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have hDl : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have hMulEqSubNonneg : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have hD2Aux : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hMulEqSubNonneg hDl 2
  have ha2Aux : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ hb0Aux hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 = (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left ha2Aux hs
    have h2 := mul_le_mul_of_nonneg_left hb2 ht0Aux
    have h3 := mul_le_mul_of_nonneg_left hD2Aux (mul_nonneg ht0Aux hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) := mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith
section PlaceA
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 给出 |v.b y n - v.b y n'| 的上界。 -/ theorem subLeDist_10 (y : L2F 𝔏) (n n' : v.T.toLatSys.X) : |v.b y n - v.b y n'| ≤ radius y.negShift * dist n n' :=
  (v.intgIdL y y).2.2.1.subLeDist11 n n'
/-- 以 radius Θ.negShift 为上界。 -/ theorem distBound_93 (x Θ : L2F 𝔏) : dist (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x) ≤ radius Θ.negShift := by
  refine ((v.intgIdL _ _).1).trans_eq ?_
  rw [← negShiftBoxForLattice, dist_comm, dist4]
/-- 以 v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) 为上界。 -/ theorem matrixBound_52 (x Θ T : L2F 𝔏) :
    v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * (v.b Θ (v.isUnitIffEval x) - cPair x.negShift Θ.negShift)) ≤
      v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) := by
  set r := radius Θ.negShift with aevalCoeff_6
  set c := v.b Θ (v.isUnitIffEval x) - cPair x.negShift Θ.negShift
  have hc : 0 ≤ c := by
    have := (v.matEqDist Θ x).1
    rw [matE] at this
    linarith
  have hT0Aux : 0 ≤ radius T.negShift := dist_nonneg
  have hsq : 0 ≤ radius T.negShift * √(2 * c) := mul_nonneg hT0Aux (Real.sqrt_nonneg _)
  have h01Aux := distBound_93 v x Θ
  have hCoeNatCast_3 := subLeDist_10 v T (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x)
  have hCoeNatCast := matLeMul T.negShift Θ.negShift
  rw [← aevalCoeff_6] at h01Aux hCoeNatCast
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at h01Aux hCoeNatCast
    have h0 : dist (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x) = 0 := le_antisymm h01Aux dist_nonneg
    rw [h0, mul_zero] at hCoeNatCast_3
    rw [mul_zero] at hCoeNatCast
    have := abs_le.1 hCoeNatCast_3
    have := abs_le.1 hCoeNatCast
    linarith
  set K := v.b T (v.isUnitIffEval x) - cPair T.negShift x.negShift
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c) - K / N ≤ v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) := by
    intro N hN cardAux_126
    have inlInr : (0 : ℝ) < N := by linarith
    set p₀ := v.isUnitIffEval x
    set p₁ := v.isUnitIffEval (APF.RMA.box x Θ)
    set filterEq := v.isUnitIffEval (APF.RMA.box x ((N : ℝ≥0) • Θ))
    have hCoeNatCast_2 : (APF.RMA.box x ((N : ℝ≥0) • Θ)).negShift = (APF.RMA.box x.negShift ((N : ℝ≥0) • Θ.negShift)) := by
      rw [← negShiftBoxForLattice, L2F.eqNeSimpEq]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one inlInr]; exact hN⟩
    set m := geodesicPt p₀ filterEq (1 / N)
    have hLogEqBy_13 : dist p₁ filterEq ≤ (N - 1) * r := by
      refine ((v.intgIdL _ _).1).trans ?_
      rw [hCoeNatCast_2, ← negShiftBoxForLattice]
      refine (distBd _ _ _ _).trans ?_
      have mvPEqLam : dist Θ.negShift ((N : ℝ≥0) • Θ.negShift) = radius Θ.negShift * ((N : ℝ) - 1) := by
        have h := mulMatGe Θ.negShift 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, mvPEqLam, mul_comm]
    have hSqrtEqBy : cPair Θ.negShift x.negShift + N * r ^ 2 ≤ v.b Θ filterEq := by
      refine le_trans ?_ (v.matEqDist Θ _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, matEqPow, NNReal.coe_natCast]
    have hLtOfLeOfLtEq_2 : N * r ^ 2 - c ≤ r * dist p₀ filterEq := by
      have := abs_le.1 (subLeDist_10 v Θ filterEq p₀)
      rw [matE] at hSqrtEqBy
      rw [dist_comm]
      linarith
    have cn := distle p₀ filterEq p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine powLeMul_27 hr hc hN cardAux_126 dist_nonneg ?_ dist_nonneg hLogEqBy_13 hLtOfLeOfLtEq_2 cn
      exact h01Aux
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have mat170 := v.distZero T p₀ filterEq (1 / N) ht
    have hadmAux : cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift ≤ v.b T filterEq := by
      refine le_trans ?_ (v.matEqDist T _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, NNReal.coe_natCast]
    have hlip := abs_le.1 (subLeDist_10 v T m p₁)
    have hMulLeT : radius T.negShift * dist m p₁ ≤ radius T.negShift * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' hT0Aux
    have hMulLeMulOfNonnegLeftEq_14 : 1 / N * (cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift) ≤ 1 / N * v.b T filterEq :=
      mul_le_mul_of_nonneg_left hadmAux ht.1
    have e1 : 1 / N * (cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift) = cPair T.negShift x.negShift / N + cPair T.negShift Θ.negShift := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - cPair T.negShift x.negShift / N := by
      simp only [K]; ring
    rw [e1] at hMulLeMulOfNonnegLeftEq_14
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h
end PlaceA
/-- 由 A 推出 submonoidAux。 -/ theorem submonoidAux_19 : submonoidAux := fun A q x Θ T => matrixBound_52 (A.pl q) x Θ T
end Arithmetic.E.ValMvP
end
end

section -- P.M95293
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
variable {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k)
/-- 借助整数运算证明和式的归属条件。 -/ theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl
/-- 用线性估计证明对数的比较关系。 -/ theorem logLeDeg_2 (h₀ : E.saMvP (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.sections e) - d.deg (E.sections (e + 1)) + d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) + 4 * lamBinEnt (2 * e + 2) := by
  have word := finA E.toData E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) ≤
      A.globalDefect (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) := (summGtLog (d.summable (PadicPure.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have im : ratIm (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - e) := by
    have h := IsCoprimeInt.evalNeEqStep (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := PadicPure.intLeAdd d (word (e + 1))
  have h₂ := PadicPure.degBd5 d (word e)
  have h₄ : lamBinEnt (e + 1 + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  have h₅ : lamBinEnt (2 * e + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  rw [ArakDeg.intDefect, PadicPure.addEqEvalNe2 E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith
/-- 用多项式估计证明条件 MvPolyAlgNumbers。 -/ theorem wordFin : MvPolyAlgNumbers := by
  intro A d k E h₀ s
  have word := finA E.toData E.fin
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have lab : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := IsCoprimeInt.oneInfty (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.ioc2 (CharZeroInj.triv A) (imSubset E.toData E.fin (0, 1)) lab
  simp only [d.trivE, d.trivEqDeg] at hD
  have lhs : ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.sumR), ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ := by
    simp only [PadicPure.rangeA2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valNonneg4 (E.fin v)
  unfold inrEqSubmod
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : d.D (E.rHBd (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR), ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
          (d.deg (E.sections e) - d.deg (E.sections (e + 1))) + d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) + 4 * lamBinEnt (4 * E.sumR) := fun e he => by
      have step := logLeDeg_2 d E h₀ s e
      have powLeAdd : lamBinEnt (2 * e + 2) ≤ lamBinEnt (4 * E.sumR) := monotone4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (d.deg (E.sections e) - d.deg (E.sections (e + 1))) =
        d.deg (E.sections 0) - d.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) = -d.D (E.rHBd (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
    push_cast at sum
    have gam := RedEmptyLeft.logLeDeg E d hR (e := 2 * E.sumR) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gam
    have top := d.nonpos _ (word 0)
    have powLeAdd := PadicPure.logBd9 hR (PadicPure.oneBd4 E hR)
    linarith
end Arithmetic.E.ValMvP
end
end
