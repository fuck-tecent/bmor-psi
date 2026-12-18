import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits
import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits2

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

/-! 比较相邻层上的距离，并说明不同尺度下单步估计的适用条件。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 -/

section -- P.M19417
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
/-- 将 hJBound、hPowBd14 等组织成一组数据。 -/ structure PowSqLe (s : Sc) (n C₀ p : ℕ) : Prop where
  hJBound : 10 ≤ s.J
  hPowBd14 : 2 ≤ s.t
  addBd6 : (n : ℝ) + 1 ≤ s.t
  powBd15 : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  powLeRightLeTransLe : 16 * s.lam ^ 2 * zilberHeights s ≤ 1
  hLogBd14 : ∀ k ≤ 2 * n + 51, Real.log (s.logLeRk2 n C₀ k) ≤ s.J
  hLogLePow : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.logLeRk2 n C₀ k : ℝ) * s.J ^ 5 ≤ s.logLeRk2 n C₀ (k + 1)
  toSubmoduleBound : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.logLeRk2 n C₀ (k + 1)
  hOneLeP : 1 ≤ p
/-- 证明 s.lam ^ c * zilberHeights s ≤ s.tiA c。 -/ theorem lamBd11 (c : ℕ) : ∀ᶠ s : Sc in subIff2, s.lam ^ c * zilberHeights s ≤ s.tiA c := by
  filter_upwards [nLeLam c, cBd 0] with s h h0
  exact h _ _ (by positivity) le_rfl le_rfl
/-- 在给定条件下推出 PowSqLe s n C₀ p.1。 -/ theorem subIff12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J, PowSqLe s n C₀ p.1 := by
  filter_upwards [cBd 10, lamBd2, evalEqDep (n + 1), evalE9 1 2, lamBd11 3, cLeLam 16, mulLePow2 n (by omega : 1 ≤ C₀),
    evalE9 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1, evalEqDep ((n + 4) * C₀ + 21)]
    with s hJA ⟨ht, htlAux, hLamEqDivEqMulInv⟩ hn hsq hκ exp148 ⟨_, hMulEqBy_2, hbase⟩ diffExp hc p
  set b : ℝ := (s.algMap n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have isCM4 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b := isCM4.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have htLeRk : ∀ k, (s.logLeRk2 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.logLeRk2, hb]
  have hbkAux : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJA, ht, hn, htlAux, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.tiA 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * zilberHeights s ≤ s.lam * s.lam ^ 2 * zilberHeights s := by gcongr; exact valNonneg23 s
      _ = s.lam ^ 3 * zilberHeights s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.logLeRk2 n C₀ k) ≤ Real.log (b ^ (k + 1)) := Real.log_le_log (by rw [htLeRk]; positivity) (by rw [htLeRk, pow_succ]; nlinarith [hbkAux k])
      _ = (k + 1) * s.logSubIff n C₀ := by rw [Real.log_pow, Sc.logSubIff]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [htLeRk, htLeRk, pow_succ b]
    nlinarith [hbkAux k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkAux k))]
  · rw [htLeRk, pow_succ b]
    nlinarith [hbkAux k]
namespace PowSqLe
variable {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p)
include h
/-- 用线性估计证明 2 ≤ s.J。 -/ theorem powLamLe : 2 ≤ s.J := by linarith [h.hJBound]
/-- 用线性估计证明 s.lam 为正。 -/ theorem lamStrictBd : 0 < s.lam := by linarith [h.hPowBd14, h.powBd15]
/-- 证明 (s.lamE : ℝ) = s.lam。 -/ theorem lamEqEqLam : (s.lamE : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
/-- 用线性估计证明 0 ≤ s.srMem 等条件。 -/ theorem valNonneg19 : 0 ≤ s.srMem ∧ s.srMem ≤ 1 := by
  have ht : 2 ≤ Real.log s.J := h.hPowBd14
  exact ⟨by unfold Sc.srMem; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
/-- 用多项式估计证明 s.lam ≤ hiN s.srMem s.lam 等条件。 -/ theorem lamBound_17 : s.lam ≤ hiN s.srMem s.lam ∧ (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.valNonneg19
  have := h.lamStrictBd
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  constructor <;> nlinarith
/-- 逐步推得 winMass s.srMem ≤ 1。 -/ theorem expBd2 : winMass s.srMem ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.valNonneg19
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
/-- 用线性估计证明 1 ≤ s.matZMod r 等条件。 -/ theorem matrixZModEqPow (r : ℕ) : 1 ≤ s.matZMod r ∧ (s.matZMod r : ℝ) = s.t ^ r := by
  have : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.hPowBd14])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
/-- 利用单调性证明 4 * ϱ * zilberHeights s ≤ 1。 -/ theorem mulLeOne_3 {ϱ : ℝ} (hLamBd3 : ϱ ≤ 2 * s.lam) : 4 * ϱ * zilberHeights s ≤ 1 := by
  have := valNonneg23 s
  have h1 : 1 ≤ s.lam := by linarith [h.hPowBd14, h.powBd15]
  have : ϱ * zilberHeights s ≤ 2 * s.lam ^ 2 * zilberHeights s := by gcongr; nlinarith
  nlinarith [h.powLeRightLeTransLe, mul_nonneg (sq_nonneg s.lam) (valNonneg23 s)]
/-- 给出 Real.log (Fintype.card (ZMod (p ^ n))) 的上界。 -/ theorem logBd27 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLePow.trans h.sq_le
/-- 以 s.J 为上界。 -/ theorem logBound_75 {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.logLeRk2 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogBd14 k hk
/-- 用线性估计证明 m / q ≤ s.J⁻¹ ^ 5。 -/ theorem addBd22 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.hJBound]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
/-- 用线性估计证明 0 ≤ s.J⁻¹ ^ (a + 1) 等条件。 -/ theorem ncardCard (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hJA : 0 < s.J := by linarith [h.hJBound]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hJA]; exact h.hJBound)
/-- 借助整数运算证明 (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1)。 -/
theorem powBoundAux_87 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) (by omega)
/-- 给出 2 * (p : ℝ) ^ (n + 1) 的上界。 -/ theorem powLeAdd_5 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.logLeRk2 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.hJBound]))).trans (h.toSubmoduleBound k)
/-- 给出 (p : ℝ) ^ n / s.logLeRk2 n C₀ (k + 1) 的上界。 -/ theorem powBoundAux_144 (k : ℕ) : (p : ℝ) ^ n / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.toSubmoduleBound k))
  have := h.powBoundAux_87
  have : 0 < s.J := by linarith [h.hJBound]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end PowSqLe
end APF.ResGeo.ENNIsDns
end
end

section -- P.M65529
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
section Defs
variable {K : Type} [Field K] {W : GsGeo K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0) (yo : (MSS → ZMod q) → W.M.F)
/-- 给出 mvPEqDet 的逐点定义。 -/ def mvPEqDet (X : MSS → ZMod q) (E : MSS → ZMod P) : W.M.F := (APF.RMA.box (ρ • yo (mvPPoly2 X fun ω => -lieLeNorm E ω)) (l • entF W X))
open Classical in
/-- 根据条件分段定义 submodZMod_17。 -/ def submodZMod_17 (E : MSS → ZMod P) : W.M.F :=
  if h : ∃ X : MSS → ZMod q, LocU (pairV X E) then stabProj E (mvPEqDet l ρ yo h.choose E) else 0
variable {yo} (hy : Eqv yo) {X : MSS → ZMod q} {E : MSS → ZMod P}
/-- 化简后得到LocU的等式。 -/ theorem posGt_3 (hu : LocU (pairV X E)) : LocU (mvPPoly2 X fun ω => -lieLeNorm E ω) :=
  let ⟨hX, _, hi⟩ := indepIff.1 hu
  (indep7 hX hi (by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h]))).1
include hy
/-- 求出 g • mvPEqDet l ρ yo X E 的等价表达式。 -/
theorem locEq_28 (hu : LocU (pairV X E)) (g : MixRen) : g • mvPEqDet l ρ yo X E = mvPEqDet l ρ yo (moveVar g X) (moveVar g E) := by
  rw [mvPEqDet, isoWithEq, smul_comm, hy g _ (posGt_3 hu), smul_comm, locE g (indepIff.1 hu).1.1]
  rfl
/-- 化简后得到关于StabFix的断言。 -/ theorem submodMatrix_75 (hu : LocU (pairV X E)) : StabFix (pairV X E) (mvPEqDet l ρ yo X E) :=
  smMatGt (submodMatrix_33 hy (posGt_3 hu) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm (indepIff.1 hu).1 (smInj _ _) l)
/-- 求出 submodZMod_17 l ρ yo E 的等价表达式。 -/ theorem submodZModEq_10 (hu : LocU (pairV X E)) : submodZMod_17 l ρ yo E = stabProj E (mvPEqDet l ρ yo X E) := by
  have ex : ∃ X : MSS → ZMod q, LocU (pairV X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (bothA ex.choose_spec hu)
  have mvPolynomialInl : moveVar g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have inlA2 : moveVar g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [submodZMod_17, dite_eq_left ex, ← smMat11 E _ g inlA2, loc3, locEq_28 l ρ hy ex.choose_spec, mvPolynomialInl, inlA2]
/-- 改写后证明关于模整数环的断言。 -/ theorem eqvSubmodZMod : Eqv (submodZMod_17 l ρ yo : (MSS → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := isRatLeSqrt (ZMod q) hE.1
  have hu := finLI hX hE hi
  rw [submodZModEq_10 l ρ hy hu, loc3, locEq_28 l ρ hy hu, submodZModEq_10 l ρ hy (X := moveVar g X) (E := moveVar g E) (hu.locA g)]
/-- 求出 (APF.RMA.box a (submodZMod_17 l ρ yo E)) 的等价表达式。 -/
theorem submodZModEq_29 [W.IsDense] {Γ : Type} {Z : MSS → Γ} (hu : LocU (pairV X E)) (hi : Indep Z (pairV X E)) {a : W.M.F}
    (hN : IsPolar a) (ha : StabFix Z a) : (APF.RMA.box a (submodZMod_17 l ρ yo E)) = stabProj (pairV Z E) (APF.RMA.box a (mvPEqDet l ρ yo X E)) := by
  rw [distUEq hi (smInj2 _ _) hN ha (submodMatrix_75 l ρ hy hu), submodZModEq_10 l ρ hy hu]
end Defs
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : SubmodZModIndepLamData T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm
omit [W.IsDense] in
/-- 以 δ 为上界。 -/ theorem distBound_253 {Δ : Type} {X : MSS → ZMod q} {A : MSS → Δ} {V : MSS → ℤ} {E : MSS → ZMod (p ^ n)} (hX : LocU X)
    (hi : Indep X A) (hV : DetBy V A) (hE : DetBy E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) : dist (yo (mvPPoly2 X fun ω => V ω - lieLeNorm E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep2 hi fun ω ω' e => by simp only [lieLeNorm, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, zMod13, sub_self]
  · have h₁ := neZeroSmLe E ω
    have h₂ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]
include hy
/-- 逐点验证模整数环的等式。 -/ theorem submodZModSubmod_3 : DistSm (ρ * δ) (submodZMod_17 l ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) fun E => l • entF W E := fun E E₀ hu => by
  obtain ⟨sub14, eqvAux_53, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  obtain ⟨hIndep_11, hIndepEqElim⟩ := indep7 (V := lieLeNorm E₀) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  obtain ⟨eAux, hElim_2⟩ := shift sub14 hBddDeg2 (smInjSm E₀)
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := fun ω => -lieLeNorm E ω) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  set E' := fun ω => E ω + E₀ ω with hEImpl
  have i₀ : Indep E₀ (pairV X E) := indep12 iX hBddDeg2
  have hIndepEq_153 : Indep (mvPPoly2 X (lieLeNorm E₀)) (pairV E' E₀) := indep2 hIndepEqElim (by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  have i₁ : Indep E₀ (pairV (mvPPoly2 X (lieLeNorm E₀)) E') := indep12 hIndepEq_153 hElim_2
  have p₀ := finLI eqv51 sub14 (indep2 iX (smInj _ _))
  have p₁ := finLI hIndep_11 eAux (indep2 hIndepEq_153 (smInj _ _))
  have hLamEqSm := (matH (W := W) eqvAux_53.1).smul l
  have submoduleZMod_2 : StabFix E₀ (l • entF W E₀) := smMat7 (smMat3 eqvAux_53.1) l
  have part : DetBy (pairV E₀ E') (pairV E₀ E) ∧ DetBy (pairV E₀ E) (pairV E₀ E') := by
    refine ⟨by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]), fun ω ω' e => ?_⟩
    simp only [pairV, Prod.mk.injEq, hEImpl] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [boxMidEqL _ (l • entF W E₀), boxMidEqL _ (l • entF W E₀), submodZModEq_29 l ρ hy p₁ i₁ hLamEqSm submoduleZMod_2, submodZModEq_29 l ρ hy p₀ i₀ hLamEqSm submoduleZMod_2,
    projMonoEq part.1 part.2]
  refine (distBd12 _ _ _).trans ?_
  have merge : ∀ {Y : MSS → ZMod q} {L : MSS → ZMod (p ^ n)}, LocU (pairV Y L) → Indep E₀ (pairV Y L) →
      (APF.RMA.box (l • entF W E₀) (mvPEqDet l ρ yo Y L)) = (APF.RMA.box (ρ • yo (mvPPoly2 Y fun ω => -lieLeNorm L ω)) (l • entF W (pairV E₀ Y))) := fun {Y L} hY hi => by
    rw [mvPEqDet, indepGtEq hi hLamEqSm submoduleZMod_2 (submodMatrix_33 hy (posGt_3 hY) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ)
      (submodMatrix_33 eqvSm (indepIff.1 hY).1 (smInj _ _) l), (entropyindep (indep2 hi (smInj _ _))).1, boxE]
  have statement_eq_proof_type : entF W (pairV E₀ (mvPPoly2 X (lieLeNorm E₀))) = entF W (pairV E₀ X) := by
    refine leBdEq (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) fun ω ω' e => ?_
    simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, statement_eq_proof_type]
  refine (distBd18 _ _ _).trans ?_
  rw [RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + lieLeNorm E₀ ω) (E := E') hValEqValIff subtypeRange (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) (by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    (fun ω => by simp [zMod13, hEImpl]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
      have h₂ : (lieLeNorm E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [neZeroSmLe E ω, neZeroSmLe E₀ ω]
  convert carry using 3
  -- 固定输入 ω，逐点比较两个函数。
  funext ω
  simp only [mvPPoly2]
  push_cast
  ring
/-- 以 2 * (ρ * δ) 为上界。 -/ theorem distLeMul_27 {E E' : MSS → ZMod (p ^ n)} (hu : LocU (pairV E E')) :
    dist (APF.RMA.box (ρ • hiN η lam • T.G j E') (submodZMod_17 l ρ yo (isHomMap E E' p))) (APF.RMA.box (ρ • hiN η lam • T.G j E') (submodZMod_17 l ρ yo E)) ≤
      2 * (ρ * δ) := by
  obtain ⟨sub14, eAux, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have fL : DetBy (isHomMap E E' p) (pairV E E') := by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])
  obtain ⟨affA, iL⟩ : LocU (isHomMap E E' p) ∧ Indep (isHomMap E E' p) E' := shift sub14 hBddDeg2 (by (intro ω ω' h; simp [h]))
  have i₀ : Indep E' (pairV X E) := indep12 iX hBddDeg2
  have i₁ : Indep E' (pairV X (isHomMap E E' p)) := indep12 (indep2 iX (zAux fL (smInj2 _ _))) iL
  have p₀ := finLI eqv51 sub14 (indep2 iX (smInj _ _))
  have p₁ := finLI eqv51 affA (indep2 iX fL)
  have eqvRefl := T.eqvReflMat j hj.le
  have real41 := ((eqvRefl.isCentered _ eAux).smul (hiN η lam)).smul ρ
  have sg16 : StabFix E' (ρ • hiN η lam • T.G j E') := smMat7 (submodMatrix_33 eqvRefl.eqv eAux (smInjSm _) _) ρ
  have part : DetBy (pairV E' E) (pairV E' (isHomMap E E' p)) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq, isHomMap] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [submodZModEq_29 l ρ hy p₁ i₁ real41 sg16, submodZModEq_29 l ρ hy p₀ i₀ real41 sg16,
    projMonoEq (Z := pairV E' (isHomMap E E' p)) (Z' := pairV E' E) (by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part]
  refine (distBd12 _ _ _).trans ?_
  have merge : ∀ {L : MSS → ZMod (p ^ n)}, LocU (pairV X L) → Indep E' (pairV X L) → (APF.RMA.box (ρ • hiN η lam • T.G j E') (mvPEqDet l ρ yo X L)) =
        (APF.RMA.box (ρ • (APF.RMA.box (yo (mvPPoly2 X fun ω => -lieLeNorm L ω)) (hiN η lam • T.G j E'))) (l • entF W X)) := fun {L} hL hi => by
    rw [mvPEqDet, (dist3 hi real41 sg16 (submodMatrix_33 hy (posGt_3 hL) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ)
      (submodMatrix_33 eqvSm eqv51 (smInj _ _) l)).2, boxE, boxMidEqL (ρ • hiN η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (distBd18 _ _ _).trans ?_
  rw [RMA.distE, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := fun ω => -lieLeNorm E ω) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨lamSm, i₂⟩ := indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hValEqValIff subtypeRange (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  have two := hP.two _ E' (finLI hValEqValIff eAux (indep2 subtypeRange (smInj2 _ _)))
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + p * lieLeNorm E' ω) (E := isHomMap E E' p) lamSm i₂ (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) fL
    (fun ω => by simp [zMod13, isHomMap]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
      have h₂ : (p : ℝ) * (lieLeNorm E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast qBd3 E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (lieLeNorm E' ω : ℝ) := mul_nonneg (by positivity) (neZeroSmLe E' ω)
      push_cast
      constructor <;> linarith [neZeroSmLe E ω]
  rw [show (mvPPoly2 (mvPPoly2 (mvPPoly2 X fun ω => -lieLeNorm E ω) fun ω => -(p * lieLeNorm E' ω)) fun ω => lieLeNorm E ω + p * lieLeNorm E' ω - lieLeNorm (isHomMap E E' p) ω) =
    mvPPoly2 X fun ω => -lieLeNorm (isHomMap E E' p) ω from funext fun ω => by simp only [mvPPoly2]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((distBd18 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)
end APF.ResGeo.ENNIsDns
end
end

section -- P.M91534
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
/-- 逐点验证平方根的等式。 -/ theorem high {lam η : ℝ} {T : TowerConstsAux W n lam η} {yh : (MSS → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : DistSm δ₁ yh fun E => lam.toNNReal • entF W E)
    (mapsToE : ∀ E E', LocU (pairV E E') → dist (APF.RMA.box (c • T.G j E') (yh (isHomMap E E' p))) (APF.RMA.box (c • T.G j E') (yh E)) ≤ δ₂)
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius (APF.RMA.box (lam.toNNReal • entF W E) (c • T.G j E')) ≤ D)
    (hν : ∀ E, LocU E → radius (polyIff (yh E)) ≤ ν) : DistSm (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨sub14, eqvAux_53, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨schemeIdealSheafData_4, hZMod_27, hZMod_26⟩ := isRatLeSqrt (ZMod (p ^ n)) hu.1
  obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (p ^ n)) (hu.1.evalEqZero hZMod_27.1)
  have i₀ : Indep E₀ schemeIdealSheafData_4 := (indep2 hZMod_26 (smInj2 _ _)).symm
  have fL : ∀ A B : MSS → ZMod (p ^ n), DetBy (isHomMap A B p) (pairV A B) := fun A B => by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])
  obtain ⟨eA2, hIndepShift⟩ : LocU (isHomMap E₀ schemeIdealSheafData_4 p) ∧ Indep (isHomMap E₀ schemeIdealSheafData_4 p) schemeIdealSheafData_4 := shift eqvAux_53 i₀ (by (intro ω ω' h; simp [h]))
  set l := lam.toNNReal
  have eqvRefl := T.eqvReflMat j hj.le
  have real41 : ∀ {L}, LocU L → IsPolar (c • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul c
  have sg16 : ∀ {L}, LocU L → StabFix L (c • T.G j L) := fun hL => submodMatrix_33 eqvRefl.eqv hL (smInjSm _) c
  have submoduleZMod_2 : StabFix (isHomMap E₀ schemeIdealSheafData_4 p) (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)) := smMat7 (smMat3 eA2.1) l
  set x := (APF.RMA.box (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)) (c • T.G j schemeIdealSheafData_4)) with hx
  have fx : StabFix (pairV E₀ schemeIdealSheafData_4) x := smMatGt (submoduleZMod_2.mono (fL _ _)) ((sg16 hZMod_27).mono (smInj2 _ _))
  have casesZero : IsPolar x := (polyIffMat hIndepShift ((matH eA2.1).smul l) submoduleZMod_2 (sg16 hZMod_27)).2 (real41 hZMod_27)
  have Gcd2 : stabProj E₀ x = l • T.f j E₀ := T.lam13 j hj c hc E₀ schemeIdealSheafData_4 (finLI eqvAux_53 hZMod_27 i₀)
  have step : ∀ {A A' : MSS → ZMod (p ^ n)}, LocU A → LocU A' → Indep A (pairV E₀ schemeIdealSheafData_4) → Indep A' (pairV (pairV A E₀) schemeIdealSheafData_4) →
      dist (stabProj (pairV E₀ A) (APF.RMA.box (APF.RMA.box (c • T.G j A') (yh A)) x)) (APF.RMA.box (yh A) (l • T.f j E₀)) ≤ √(2 * D * ν) ∧
      (APF.RMA.box (APF.RMA.box (c • T.G j A') (yh (isHomMap A A' p))) x) =
        (APF.RMA.box (APF.RMA.box (c • T.G j A') (c • T.G j schemeIdealSheafData_4)) (APF.RMA.box (yh (isHomMap A A' p)) (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)))) ∧
      LocU (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) := fun {A A'} powMemMem hNegNeZero iA hIndep7 => by
    have xEqZero : StabFix (pairV (pairV A E₀) schemeIdealSheafData_4) (yh A) := (hy.evalEqU powMemMem).mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    have fx' : StabFix (pairV (pairV A E₀) schemeIdealSheafData_4) x := fx.mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    obtain ⟨affA, iL⟩ : LocU (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) ∧ Indep (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) (pairV A' schemeIdealSheafData_4) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * schemeIdealSheafData_4 ω))
        (finLI powMemMem eqvAux_53 (indep2 iA (smInj _ _))) (hIndep7.elimA (iA.elimA i₀).1).2 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    refine ⟨?_, ?_, affA⟩
    · rw [← (dist3 hIndep7 (real41 hNegNeZero) (sg16 hNegNeZero) xEqZero fx').2,
        projMatEq hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) (real41 hNegNeZero) (sg16 hNegNeZero) (smMatGt xEqZero fx'), boxMidEqL (yh A), boxMidEqL (yh A), ← Gcd2]
      have := distLeMul17 iA.symm (smInj _ _) (smInjSm A) fx (hy.evalEqU powMemMem) casesZero
        (Gcd2 ▸ ((T.eqvInd j hj).isCentered _ eqvAux_53).smul l) (hD _ _ eA2 hZMod_27) ((uId4 (hy.evalEqU powMemMem)).symm ▸ hν A powMemMem)
      rwa [uId4 (hy.evalEqU powMemMem)] at this
    · rw [hx, boxMidEqL (l • entF W _)]
      exact (dist2 iL.symm (real41 hNegNeZero) (real41 hZMod_27)
        ((polyIffMat (indep2 hIndep7 (smInj2 _ _)) (real41 hNegNeZero) (sg16 hNegNeZero) (sg16 hZMod_27)).2 (real41 hZMod_27))
        ((sg16 hNegNeZero).mono (smInj _ _)) ((sg16 hZMod_27).mono (smInj2 _ _))
        ((hy.evalEqU (indepIff.1 affA).1).mono (smInj _ _)) (submoduleZMod_2.mono (smInj2 _ _))).2.2
  have hIndepEq_15 : Indep E (pairV E₀ schemeIdealSheafData_4) := ((indep2 hZMod_26 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]) : DetBy (pairV E₀ E) (pairV E E₀))).elimA
    hBddDeg2.symm).1.symm.mono (smInjSm _) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨powMemMem, iA⟩ := shift sub14 hIndepEq_15 (smInj _ _)
  obtain ⟨hNegNeZero, hIndep7⟩ := shift eAux hElim_2 (smInj2 _ _)
  obtain ⟨a₀, b₀, affA⟩ := step sub14 eAux hIndepEq_15 hElim_2
  obtain ⟨a₁, b₁, -⟩ := step powMemMem hNegNeZero iA (indep2 hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])))
  have hIndepEq_35 := (distBd18 _ _ x).trans (mapsToE E E' (finLI sub14 eAux (indep2 hElim_2 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))).symm))
  have hIndepEq_41 := (distBd18 _ _ x).trans (mapsToE _ _ (finLI powMemMem hNegNeZero (indep2 hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))).symm))
  have flat := T.hLe_15 j hj.le _ _ (finLI eAux hZMod_27 (indep2 hElim_2 (smInj2 _ _)))
  rw [b₀] at hIndepEq_35
  rw [b₁, ← boxE, flat, boxE, show isHomMap (fun ω => E ω + E₀ ω) (fun ω => E' ω + schemeIdealSheafData_4 ω) p =
    fun ω => isHomMap E E' p ω + isHomMap E₀ schemeIdealSheafData_4 p ω from funext fun ω => by simp only [isHomMap]; ring] at hIndepEq_41
  have mid := (distBd17 (APF.RMA.box (c • T.G j E') (c • T.G j schemeIdealSheafData_4)) _ _).trans (up _ _ affA)
  have exMatFull := (distBd12 (pairV E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le hIndepEq_41) mid) hIndepEq_35))
  have part : DetBy (pairV E₀ E) (pairV E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [projMonoEq (Z' := pairV E₀ E) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ exMatFull) a₀).trans_eq (by ring))
variable {s : Sc} {C₀ : ℕ} (h : PowSqLe s n C₀ p) {T : TowerConstsAux W n s.lam s.srMem} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (MSS → ZMod q) → W.M.F} (hS : sm7 T j δ yo) {ρ : ℝ≥0}
include h hS
/-- 逐步推得平方根的等式。 -/ theorem low (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius (APF.RMA.box (ρ • T.q j E) (s.lamE • entF W E')) ≤ D)
    (hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submodZMod_17 s.lamE ρ yo E)) ≤ ν) :
    DistSm (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lamE • T.G (j + 1) E) (submodZMod_17 s.lamE ρ yo) := fun E' E hu => by
  obtain ⟨eAux, sub14, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have hIndepEq_74 := finLI eqv51 sub14 (indep2 iX (smInj2 _ _))
  obtain ⟨B, hComapEqHB, iMemRules⟩ := isRatLeSqrt (ZMod (p ^ n)) (eAux.1.evalEqZero hIndepEq_74.1)
  have eqvRefl := T.hLt2 j hj
  have hValEqValIff := posGt_3 hIndepEq_74
  set arRoth := mvPPoly2 X fun ω => -lieLeNorm E ω with hAlgebraMapCoeff
  have fWImpl : DetBy arRoth (pairV X E) := by rw [hAlgebraMapCoeff]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])
  have step : ∀ {B₁ A : MSS → ZMod (p ^ n)}, LocU (pairV B₁ A) → Indep (pairV B₁ A) (pairV X E) →
      dist (stabProj (pairV A E) (APF.RMA.box (APF.RMA.box (ρ • T.q j B₁) (s.lamE • entF W fun ω => A ω + B₁ ω)) (mvPEqDet s.lamE ρ yo X E)))
        (APF.RMA.box (s.lamE • T.G (j + 1) A) (submodZMod_17 s.lamE ρ yo E)) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (APF.RMA.box (APF.RMA.box (ρ • T.q j B₁) (s.lamE • entF W fun ω => A ω + B₁ ω)) (mvPEqDet s.lamE ρ yo X E)) =
        (APF.RMA.box (ρ • (APF.RMA.box (T.q j B₁) (yo arRoth))) (s.lamE • entF W (pairV (fun ω => A ω + B₁ ω) X))) := fun {B₁ A} hProdEq_3 mvPolyAux_1032 => by
    obtain ⟨hIndepIff_23, powMemMem, i₁⟩ := indepIff.1 hProdEq_3
    obtain ⟨uS, algebraMapIdeal⟩ := shift powMemMem i₁.symm (smInjSm B₁)
    have instValSubrMax := (eqvRefl.isCentered _ hIndepIff_23).smul ρ
    have hLamEqSm := (matH (W := W) uS.1).smul s.lamE
    have algMap5 : StabFix (pairV B₁ A) (ρ • T.q j B₁) := submodMatrix_33 eqvRefl.eqv hIndepIff_23 (smInj _ _) ρ
    have submoduleZMod_2 : StabFix (pairV B₁ A) (s.lamE • entF W fun ω => A ω + B₁ ω) := submodMatrix_33 eqvSm uS (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) _
    have casesZero := (polyIffMat algebraMapIdeal.symm instValSubrMax (submodMatrix_33 eqvRefl.eqv hIndepIff_23 (smInjSm _) ρ) (smMat7 (smMat3 uS.1) s.lamE)).2 hLamEqSm
    constructor
    · have e := add17 (eqvSmul eqvRefl.eqv ρ) s.lamE (finLI powMemMem hIndepIff_23 i₁.symm)
      obtain ⟨n₄, rat4⟩ := T.hLamGt j hj ρ hρ A powMemMem
      have e' := submodZModEq_10 s.lamE ρ hS.eqv hIndepEq_74
      have := distLeMul17 mvPolyAux_1032 (smInj2 _ _) (smInj2 _ _) (smMatGt algMap5 submoduleZMod_2) (submodMatrix_75 s.lamE ρ hS.eqv hIndepEq_74) casesZero (e ▸ n₄)
        (hD _ _ hIndepIff_23 uS) (e' ▸ hν E sub14)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((distBd18 _ _ _).trans (Real.le_sqrt_of_sq_le rat4)))
    · rw [mvPEqDet, ← (dist2 mvPolyAux_1032 instValSubrMax hLamEqSm casesZero algMap5 submoduleZMod_2 (submodMatrix_33 hS.eqv hValEqValIff fWImpl ρ)
        (submodMatrix_33 eqvSm eqv51 (smInj _ _) _)).2.2, (entropyindep (mvPolyAux_1032.mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) (smInj _ _))).1, boxE,
        boxE]
  have i₀ : Indep (pairV B E') (pairV X E) := (iMemRules.elimA (iX.elimA hBddDeg2).2).1
  have u₀ := finLI hComapEqHB eAux (indep2 iMemRules (smInj _ _))
  obtain ⟨u₁, i₁⟩ : LocU (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) (pairV X E) :=
    shift (f := fun ω => (sm2 _ (lieLeNorm X) ω - E ω, E ω)) u₀ i₀ (by (intro ω ω' h; simp only [pairV, lieLeNorm, sm2, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have statement_eq_proof_type : entF W (pairV (fun ω => (E' ω + E ω) + (B ω + (sm2 _ (lieLeNorm X) ω - E ω))) X) = entF W (pairV (fun ω => E' ω + B ω) X) := by
    refine leBdEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [pairV, Prod.mk.injEq, sm2, lieLeNorm] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : DetBy (pairV E' E) (pairV (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have hIndepEq_53 : Indep B arRoth := indep2 iMemRules (zA2 fWImpl (smInj2 _ _))
  have degEv := hS.degEv arRoth hValEqValIff B hComapEqHB hIndepEq_53
  have wrap := (smLePow eqv51 (V := fun ω => -lieLeNorm E ω) (indep2 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))) (m := (p : ℝ) ^ n)
    fun ω => by simpa using qBd E ω).trans realAux_31
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) (indepIff.1 u₁).1
    (shift (f := fun ω => ((arRoth ω).val : ZMod (p ^ n))) hComapEqHB hIndepEq_53 (by (intro ω ω' h; simp [h]))).1
    ((mesSmLe fun ω hNeA hw => hNeA (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, zMod13] at this
      rw [sm2, sub_eq_add_neg, ← this, lieLeNorm, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.ncardCard 3, h.ncardCard 4])))
  have exMatFull : dist (APF.RMA.box (ρ • (APF.RMA.box (T.q j (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω))) (yo arRoth)))
      (s.lamE • entF W (pairV (fun ω => E' ω + B ω) X)))
      (APF.RMA.box (ρ • (APF.RMA.box (T.q j B) (yo arRoth))) (s.lamE • entF W (pairV (fun ω => E' ω + B ω) X))) ≤ ρ * (δ + 1) := by
    refine (distBd18 _ _ _).trans ?_
    rw [RMA.distE]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((distBd18 _ _ _).trans dq) degEv).trans ?_)) ρ.coe_nonneg
    linarith [h.mulLeOne_3 h.lamBound_17.2]
  rw [b₀] at a₀
  rw [b₁, statement_eq_proof_type, projMonoEq (Z' := pairV E' E) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((distBd12 _ _ _).trans exMatFull)) a₀).trans_eq (by ring))
/-- 以 ρ * (3 * δ + 1) 为上界。 -/
theorem distLeAdd_13 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : SubmodZModIndepLamData T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : MSS → ZMod q} {X' : MSS → ZMod q'} {E : MSS → ZMod (p ^ n)}
    (eqv51 : LocU X) (sub14 : LocU E) (hi : Indep X (pairV E X')) (hat : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))) (submodZMod_17 s.lamE ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := lieLeNorm X') eqv51 hi (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have hIndepEq_49 := finLI hValEqValIff sub14 (indep2 subtypeRange (smInj _ _))
  have xMembership_2 : DetBy X (pairV (mvPPoly2 X (lieLeNorm X')) X') := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at e
    simpa [e.2] using e.1
  rw [submodZModEq_10 s.lamE ρ hS.eqv hIndepEq_49, ← resEq subtypeRange (smInj _ _) (submodMatrix_75 s.lamE ρ hS.eqv hIndepEq_49),
    ← resEq subtypeRange (smInj2 _ _) (smMatGt (submodMatrix_33 hS.eqv eqv51 xMembership_2 ρ) (submodMatrix_33 eqvSm hValEqValIff (smInj _ _) _))]
  refine (distBd12 _ _ _).trans ((distBd18 _ _ _).trans ?_)
  rw [RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : MSS → ℤ := fun ω => if E ω = sm2 _ (lieLeNorm X') ω then lieLeNorm X' ω - lieLeNorm E ω else 0 with hV
  have fVA : DetBy V (pairV E X') := by rw [hV]; (intro ω ω' h; simp only [pairV, lieLeNorm, sm2, Prod.mk.injEq] at h ⊢; simp [h])
  have one := hP.one X V eqv51 (indep2 hi fVA) fun ω => by
    have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
    have h₂ := qBd3 X' ω
    have h₃ := neZeroSmLe E ω
    have h₄ := neZeroSmLe X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zMod13, e, sm2, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := opTgt h.powLamLe hq hS.eqv hS.up (indep7 eqv51 hi fVA).1 (posGt_3 hIndepEq_49)
    ((mesSmLe fun ω hNeA e => hNeA (by simp only [mvPPoly2, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (mvPPoly2 (mvPPoly2 X (lieLeNorm X')) fun ω => -lieLeNorm E ω)) (yo (mvPPoly2 X V)), h.mulLeOne_3 h.lamBound_17.2]
end APF.ResGeo.ENNIsDns
end
end

section -- P.M74619
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
omit [NeZero p] in
/-- 改写后证明左端表达式等于 shiftProj W l y L。 -/ theorem add56 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (MSS → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : MSS → Γ} {Q : MSS → Δ} (hu : LocU (pairV E Q)) (hL : LocU L) (hi : Indep (pairV E Q) L) :
    stabProj L (APF.RMA.box (y (fun ω => E ω - L ω)) (l • entF W (pairV E Q))) = shiftProj W l y L := by
  obtain ⟨sub14, subalgebraAux_21, hESubtypeRange⟩ := indepIff.1 hu
  have logMvPoly : Indep Q (pairV E L) := (indep12 hi.symm hESubtypeRange).mono (smInjSm _) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨uD, frameFrame⟩ := indepGt6 sub14 (indep3 hi (smInj _ _)) (smInjSm L)
  have xEqZero : StabFix (pairV E L) (y fun ω => E ω - L ω) := (hy.evalEqU uD).mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  have evenFm : StabFix (pairV E L) (l • entF W E) := submodMatrix_33 eqvSm sub14 (smInj _ _) l
  have hMulLeQ := (matH (W := W) subalgebraAux_21.1).smul l
  have mvPolynomialEval_2 : StabFix Q (l • entF W Q) := smMat7 (smMat3 subalgebraAux_21.1) l
  rw [(entropyindep hESubtypeRange).1, boxE, boxMidEqL (l • entF W E), ← indepGtEq logMvPoly hMulLeQ mvPolynomialEval_2 xEqZero evenFm,
    projMatEq logMvPoly (smInj2 _ _) hMulLeQ mvPolynomialEval_2 (smMatGt xEqZero evenFm), add17 hy l (finLI hL uD frameFrame.symm)]
  simp
include h
omit [NeZero p] [W.IsDense] in
/-- 给出 dist (entF W X) (entF W (pairV E Q)) 的上界。 -/ theorem zModE30 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : MSS → ZMod q} {E : MSS → ZMod m}
    {Q : MSS → Fin (q / m)} (hX : Loc X) (hu : Loc (pairV E Q))
    (hpr : eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) : dist (entF W X) (entF W (pairV E Q)) ≤ 2 * zilberHeights s := by
  have back : DetBy (pairV E Q) fun ω => lieLeNorm E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have card2 : E ω = E ω' := by simpa [zMod13] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [lieLeNorm, card2, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext card2 (Fin.ext e)
  have univ6 : DetBy (fun ω => lieLeNorm E ω + m * (Q ω : ℕ)) (pairV E Q) := by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : MSS → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ := fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [leBdEq (zInj X) (by (intro ω ω' h; simp only [lieLeNorm, Nat.cast_inj] at h ⊢; simp [h]) : DetBy (lieLeNorm X) X), leBdEq back univ6]
  refine distLeMul_14 h.powLamLe (hX.rootConjecture (by (intro ω ω' h; simp only [lieLeNorm, Nat.cast_inj] at h ⊢; simp [h]))) (hu.rootConjecture univ6) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pairV E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m
/-- 选取 E₀ 使 FilterPrimesPrimes s E₀ (lieLeNorm X')。 -/
theorem maxIdealId2 {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (hLamBd4 : ρ ≤ s.lam)
    {X' : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (hmqAux : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : MSS → ZMod (p ^ n)} (eAux_3 : LocU X₀)
    (hSubmodDistinct_5 : eventProb (fun ω => X₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod (V := sm2 (p ^ n) V) hi.symm (by (intro ω ω' h; simp only [sm2] at h ⊢; simp [h])) eA2
  obtain ⟨E₀, eqvAux_53, hSubmod_22, hSubmodDistinct_4⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iL.symm (by (intro ω ω' h; simp only [lieLeNorm, sm2] at h ⊢; simp [h])) eAux_3
  replace idealA5 := idealA5.trans hSmNe3
  replace hSubmodDistinct_4 := hSubmodDistinct_4.trans hSubmodDistinct_5
  refine ⟨E₀, ⟨eqvAux_53, hSubmodDistinct_4.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 hX iL.symm (smInj2 _ _)
  obtain ⟨E'', Q, hESubtypeRange_2, hESubtypeRange, split⟩ := fEqCoeff hle hValEqValIff subtypeRange
  replace split := split.trans (by exact_mod_cast realAux_31)
  have wrap := (smLePow hX hi hm).trans hmqAux
  have hIndepIffEq_10 := (indepIff.1 hESubtypeRange_2).1
  have uD := (indepGt6 hIndepIffEq_10 (hESubtypeRange.mono (smInj _ _) (smInj _ _)) (smInjSm L)).1
  have boundRange : eventProb (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (addBd5 (addBd10 hSubmodDistinct_4 idealA5) (addBd10 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, sm2] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, zMod13] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have eqvRefl := T.hLt2 j hj
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) eqvAux_53 uD boundRange
  have natStarEqGt := zModE30 (W := W) h hq hValEqValIff.1 hESubtypeRange_2.1 (split.trans (by linarith))
  have instLogDetMax := opTgt h.powLamLe h.logBd27 (T.eqvReflMat (j + 1) hj).eqv (oneSmulGe (T.diffHj (j + 1) hj)) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V))) with hu
  set u' := (APF.RMA.box (ρ • T.q j (fun ω => E'' ω - L ω)) (s.lamE • entF W (pairV E'' Q))) with hu'
  have e₁ : stabProj (pairV L V) u = stabProj V u := resEq hSubmod_22 (smInj2 _ _)
    (smMatGt (submodMatrix_33 eqvRefl.eqv eqvAux_53 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm hValEqValIff (by (intro ω ω' h; simp only [pairV, mvPPoly2, Prod.mk.injEq] at h ⊢; simp [h])) _))
  have e₂ : stabProj (pairV L V) u' = stabProj L u' := resEq hESubtypeRange (smInj _ _)
    (smMatGt (submodMatrix_33 eqvRefl.eqv uD (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm hESubtypeRange_2 (smInj _ _) _))
  have e₃ : stabProj L u' = shiftProj W s.lamE (fun E' => ρ • T.q j E') L :=
    add56 (eqvSmul eqvRefl.eqv ρ) s.lamE hESubtypeRange_2 affA (indep2 hESubtypeRange (smInj _ _))
  have SubmodIdealCondCond := Real.le_sqrt_of_sq_le (T.hLamGt j hj ρ hρ L affA).2
  have hDistEqBy_26 : dist u u' ≤ 2 := by
    refine (distBd _ _ _ _).trans ?_
    rw [RMA.distE, RMA.distE, h.lamEqEqLam]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * zilberHeights s) := by
      refine mul_le_mul hLamBd4 (dq.trans ?_) dist_nonneg h.lamStrictBd.le
      have := h.lamBound_17.2
      have := valNonneg23 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left natStarEqGt h.lamStrictBd.le
    nlinarith [h.powLeRightLeTransLe, h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBd]), valNonneg23 s, h.lamStrictBd]
  have mAux_3 : dist (s.lamE • T.G (j + 1) L) (s.lamE • T.G (j + 1) E) ≤ 1 := by
    rw [RMA.distE, h.lamEqEqLam]
    refine (mul_le_mul_of_nonneg_left instLogDetMax h.lamStrictBd.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBd])
  have evalBd := (distBd12 (pairV L V) u u').trans hDistEqBy_26
  rw [e₁, e₂, e₃] at evalBd
  linarith [dist_triangle4 (stabProj V u) (shiftProj W s.lamE (fun E' => ρ • T.q j E') L) (s.lamE • T.G (j + 1) L)
    (s.lamE • T.G (j + 1) E), show dist (shiftProj W s.lamE (fun E' => ρ • T.q j E') L) (s.lamE • T.G (j + 1) L) ≤ _ from SubmodIdealCondCond]
/-- 选取 E₁、E₂ 使 LocU (pairV E₁ E₂)。 -/ theorem symNe {x x' : (MSS → ZMod (p ^ n)) → W.M.F} {X Y : MSS → ℤ} {Q : ℤ} {E' L₀ : MSS → ZMod (p ^ n)} (hx : CtrEqv x)
    (hx' : CtrEqv x') (le : Le x (entF W)) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (eAux : LocU E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hSmNe2 : eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ 8 * zilberHeights s := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  set V := fun ω => X ω + Q * Y ω with hV
  have fVA : DetBy (sm2 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod hi.symm fVA eA2
  replace idealA5 := idealA5.trans hSmNe3
  obtain ⟨u₁, i₁⟩ := indepGt6 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) affA (indep3 iL (smInj _ _))
    (by (intro ω ω' h; simp [h]))
  refine ⟨_, E', finLI u₁ eAux i₁, ?_, fun E hE => ?_⟩
  · refine (addBd5 idealA5 hSmNe2 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, sm2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show isHomMap (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [isHomMap], boxMidEqL,
    projMatEq iL.symm (smInj2 _ _) (hx'.isCentered _ eAux) (hx'.eqv.evalEqU eAux) ((hx.eqv.evalEqU affA).mono (smInj _ _))]
  have d₁ := distLeAdd6 h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hi.2.1 fVA idealA5 (by linarith)
  have d₂ := opTgt h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (stabProj V (x L)) (x E) (x L)]
end APF.ResGeo.ENNIsDns
end
end

section -- P.M92858
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hS : sm7 T j δ yo)
  (hP : PderivGt T s j δ q' yo)
  (mulEqCard : ∀ Y : MSS → ZMod q', LocU Y → ∃ E : MSS → ZMod (p ^ n), LocU E ∧ eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP mulEqCard
/-- 选取 X 使 LocU X。 -/ theorem zModLeDist_2 {Δ : Type} {X₁ : MSS → ZMod q} {A : MSS → Δ} {Z : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ A)
    (hZImpl : DetBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (hmqAux : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : MSS → ZMod q) (E : MSS → ZMod (p ^ n)), LocU X ∧ LocU E ∧ Indep X (pairV E A) ∧ Indep E (pairV X₁ A) ∧
      dist (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
        (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))) ≤ 3 * δ + 1 ∧
      dist (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E)) (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j E)) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := isRatLeSqrt (ZMod q') (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₀, dist12, distLeMul2⟩ := mulEqCard Y hY
  obtain ⟨E, hE, hBddDeg2, hMap_81⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm Y)) iY (by (intro ω ω' h; simp only [lieLeNorm, sm2] at h ⊢; simp [h])) dist12
  have hat := hMap_81.trans distLeMul2
  have hIndepEqElim_2 : Indep X₁ (pairV (pairV E Y) A) := (hBddDeg2.elimA hi).2
  obtain ⟨eqv51, iX⟩ := indep7 (V := fun ω => -(p * lieLeNorm Y ω)) hX hIndepEqElim_2 (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  set X := mvPPoly2 X₁ fun ω => -(p * lieLeNorm Y ω) with hAlgEqEval
  have hIndepEq_32 : Indep Y A := indep2 iY (smInj2 _ _)
  have hIndepEq_25 : Indep E (pairV X₁ A) := indep3 hBddDeg2 (smInj _ _)
  obtain ⟨hIndep_17, -⟩ := indep7 hY hIndepEq_32 hZImpl
  obtain ⟨hSubmod_9, -⟩ := indep7 hE (indep2 hIndepEq_25 (smInj2 _ _)) hZImpl
  have wrap := (smLePow hY (indep2 hIndepEq_32 hZImpl) hm).trans hmqAux
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨-, s3A⟩ := h.ncardCard 3
  have hWrap : DetBy (mvPPoly2 Y Z) (pairV (pairV E Y) A) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e
    simp only [mvPPoly2, e.1.2, hZImpl ω ω' e.2]
  have hByEq_36 : FilterPrimesPrimes s (mvPPoly2 E Z) (lieLeNorm (mvPPoly2 Y Z)) := by
    refine ⟨hSubmod_9, (addBd5 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [sm2, not_not] at h₁ h₂ ⊢
    rw [h₂, mvPPoly2, h₁, Int.cast_add]
  have hIndepEq_41 := hP X (mvPPoly2 Y Z) (mvPPoly2 E Z) (finLI eqv51 hIndep_17 (indep2 iX hWrap)) hByEq_36
  have hIndepEq_35 := hP X Y E (finLI eqv51 hY (indep2 iX (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])))) ⟨hE, hat.trans (by linarith)⟩
  have back : (mvPPoly2 X fun ω => p * lieLeNorm Y ω) = X₁ := funext fun ω => by simp [hAlgEqEval, mvPPoly2]
  rw [back] at hIndepEq_35
  refine ⟨X, E, eqv51, hE, indep2 iX (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])), hIndepEq_25, ?_, hIndepEq_35⟩
  have u₁ := (indep7 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hZImpl ω ω' e]).1
  have lamSm := (indep7 (V := fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω) eqv51 iX fun ω ω' e => by
    simp only [lieLeNorm, hWrap ω ω' e]).1
  have up := opTgt h.powLamLe hq hS.eqv hS.up u₁ lamSm ((mesSmLe fun ω hNeA hw => hNeA (by
    simp only [mvPPoly2, hAlgEqEval] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.mulLeOne_3 h.lamBound_17.2
  have := distBd18 (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω))
    (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))
  linarith [dist_triangle (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
    (APF.RMA.box (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
    (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))]
include hj
/-- 给出 dist (yo (mvPPoly2 X₁ V)) (yo X₁) 的上界。 -/
theorem distLeAdd_7 {m : ℝ} (hmqAux : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (mvPPoly2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have hValSubringEqRangeStep : DetBy (fun ω => V ω / p) V := by (intro ω ω' h; simp [h])
  obtain ⟨X, E, -, sub14, -, hBddDeg2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValSubringEqRangeStep small hmqAux
  have statement_eq_proof_type : T.G j (mvPPoly2 E fun ω => V ω / p) = T.G j E := by
    refine T.zMod_24 j hj.le _ _ (indep7 sub14 (indep2 hBddDeg2 (smInj2 _ _)) hValSubringEqRangeStep).1 sub14 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [mvPPoly2] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [statement_eq_proof_type, div] at d₁
  have eqvRefl := T.eqvReflMat j hj.le
  have cancel := (dist3 hBddDeg2 ((eqvRefl.isCentered E sub14).smul (hiN s.srMem s.lam)) (submodMatrix_33 eqvRefl.eqv sub14 (smInjSm _) _)
    ((hS.eqv.evalEqU (indep7 hX hi (smInjSm V)).1).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, Prod.mk.injEq] at h ⊢; simp [h]))) ((hS.eqv.evalEqU hX).mono (smInj _ _))).1
  rw [← cancel, boxMidEqL _ (yo (mvPPoly2 X₁ V)), boxMidEqL _ (yo X₁)]
  linarith [dist_triangle_right (APF.RMA.box (yo (mvPPoly2 X₁ V)) (hiN s.srMem s.lam • T.G j E)) (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E))
    (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j E))]
/-- 以 4 * δ + 1 为上界。 -/ theorem distLeAdd_10 (hmqAux : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {E' : MSS → ZMod (p ^ n)}
    (hu : LocU (pairV X₁ E')) : dist (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω))) (hiN s.srMem s.lam • T.G j E'))
      (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E')) ≤ 4 * δ + 1 := by
  obtain ⟨hX, eAux, hi⟩ := indepIff.1 hu
  have hValSubringEqRangeStep : DetBy (fun ω => -lieLeNorm E' ω) E' := by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h])
  obtain ⟨X, E, eqv51, sub14, iX, hBddDeg2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValSubringEqRangeStep
    (m := (p : ℝ) ^ n) (fun ω => by simpa using qBd E' ω) hmqAux
  simp only [mul_neg] at d₁
  set R := hiN s.srMem s.lam
  have eqvRefl := T.eqvReflMat j hj.le
  have hIndepEq_13 : Indep E E' := indep2 hBddDeg2 (smInj2 _ _)
  obtain ⟨uD, frameFrame⟩ := indep7 sub14 hIndepEq_13 hValSubringEqRangeStep
  have real41 : ∀ {L}, LocU L → IsPolar (R • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul R
  have sg16 : ∀ {L}, LocU L → StabFix L (R • T.G j L) := fun hL => submodMatrix_33 eqvRefl.eqv hL (smInjSm _) R
  have flat : (APF.RMA.box (R • T.G j (mvPPoly2 E fun ω => -lieLeNorm E' ω)) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (R • T.G j E')) := by
    have := T.hLe_15 j hj.le _ _ (finLI uD eAux frameFrame)
    rw [show (fun ω => mvPPoly2 E (fun ω => -lieLeNorm E' ω) ω + E' ω) = E from funext fun ω => by simp [mvPPoly2, zMod13]] at this
    rw [← boxE, ← boxE, this]
  have move : ∀ {X₂ : MSS → ZMod q}, LocU X₂ → Indep E (pairV X₂ E') →
      (APF.RMA.box (APF.RMA.box (yo X₂) (R • T.G j (mvPPoly2 E fun ω => -lieLeNorm E' ω))) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (APF.RMA.box (yo X₂) (R • T.G j E'))) ∧
      (APF.RMA.box (APF.RMA.box (yo X₂) (R • T.G j E)) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (APF.RMA.box (yo X₂) (R • T.G j E'))) := fun {X₂} lamSm i₂ => by
    have xEqZero := (hS.eqv.evalEqU lamSm).mono (smInj X₂ E')
    have fb := (sg16 eAux).mono (smInj2 X₂ E')
    have i₃ := (indep7 sub14 i₂ (zA2 hValSubringEqRangeStep (smInj2 _ _))).2
    constructor
    · rw [boxMidEqL (yo X₂), ← (dist3 i₃ (real41 uD) (sg16 uD) xEqZero fb).2, indepGtEq i₃ (real41 uD) (sg16 uD) xEqZero fb, flat,
        indepGtEq i₂ (real41 sub14) (sg16 sub14) xEqZero fb]
    · rw [boxMidEqL (yo X₂), ← (dist3 i₂ (real41 sub14) (sg16 sub14) xEqZero fb).2]
  have u₁ := (indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hX hi (by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h]))).1
  have i₁ : Indep E (pairV (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω)) E') := indep2 hBddDeg2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  have hIndepEqElim : Indep E (pairV X E') := (iX.elimA hIndepEq_13).2
  have e₁ := (distBd18 _ _ (R • T.G j E')).trans d₁
  have e₀ := (distBd18 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move eqv51 hIndepEqElim).1] at e₁
  rw [(move hX hBddDeg2).2, (move eqv51 hIndepEqElim).2] at e₀
  have fb := (sg16 eAux).mono (smInj2 X₁ E')
  rw [← (dist3 hBddDeg2 (real41 sub14) (sg16 sub14) (smMatGt ((hS.eqv.evalEqU u₁).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))) fb)
    (smMatGt ((hS.eqv.evalEqU hX).mono (smInj _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end APF.ResGeo.ENNIsDns
end
end

section -- P.M13212
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
/-- 改写后证明 polyIff (x E) = polyIff (x E')。 -/ theorem conjHEEq_2 {K : Type} [Field K] {W : GsGeo K} {Γ : Type} [Fintype Γ] {x : (MSS → Γ) → W.M.F} (hx : Eqv x)
    {E E' : MSS → Γ} (hE : LocU E) (hEImpl : LocU E') : polyIff (x E) = polyIff (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hEImpl.1 (bothA hE hEImpl)
  rw [← hx g E hE, (polyIffE g _).1]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
/-- 用线性估计证明 radius (s.lamE • entF W E) ≤ s.lam * s.t。 -/
theorem lamEqLeLam {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (s.lamE • entF W E) ≤ s.lam * s.t := by
  rw [val3, h.lamEqEqLam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.hPowBd14])).2 h.lamStrictBd.le
  rw [radiusentropy hE.1, hE.H, ZMod.card]
  exact h.hLogLePow
include hj
omit [W.IsDense] in
/-- 给出 radius (hiN s.srMem s.lam • T.G j E) 的上界。 -/
theorem lamBound_19 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (hiN s.srMem s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  rw [val3]
  refine mul_le_mul h.lamBound_17.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.hPowBd14])).2 (valNN _)
    (by linarith [h.lamStrictBd])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.hPowEqMul j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.expBd2, h.addBd6, h.hPowBd14]
omit [W.IsDense] in
/-- 逐步推得 radius (T.q j E) ≤ 2 * s.lam * s.t。 -/ theorem lamBd20 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.hLamBd j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lamStrictBd]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.hPowBd14], by nlinarith [h.addBd6, h.hPowBd14]⟩
/-- 选取 yh 使 SubmodSubmodCondCond T j (5 * ε) yh。 -/ theorem eval8 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (MSS → ZMod q) → W.M.F} {X : MSS → ZMod q} {X' : MSS → ZMod q'}
    (hS : sm7 T j δ yo) (hP : SubmodZModIndepLamData T j δ (2 * q') yo) (hu : LocU (pairV X X')) {E₀ : MSS → ZMod (p ^ n)}
    (eqvAux_53 : LocU E₀) (hSubmodDistinct_4 : eventProb (fun ω => E₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hvAux : radius (polyIff (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X')))))) ≤ δ) :
    ∃ yh, SubmodSubmodCondCond T j (5 * ε) yh ∧
      ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))) (yh E) ≤ 5 * ε := by
  obtain ⟨eqv51, -, iX⟩ := indepIff.1 hu
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  have hLamBd4 : (1 : ℝ) ≤ ρ := hρ
  have hMulEqLeMulOfOneLeLeft : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) hLamBd4
  have algMap148 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have hq0Aux : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * s.t := mul_nonneg h.lamStrictBd.le (by linarith [h.hPowBd14])
  have hlt' : s.lam * s.t ≤ ρ * (s.lam * s.t) := le_mul_of_one_le_left hlt hLamBd4
  have eqv : Eqv (submodZMod_17 s.lamE ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) := eqvSubmodZMod s.lamE ρ hS.eqv
  have up := submodZModSubmod_3 hj hS.eqv hP (by linarith) s.lamE ρ
  obtain ⟨E₁, hSubmod_9, hIndepEq_15, hSubmod_16⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iX.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eqvAux_53
  replace hSubmod_16 := hSubmod_16.trans hSubmodDistinct_4
  have d₁ := distLeAdd_13 hj h hS (ρ := ρ) hq hP (by linarith [h.powBoundAux_87]) (by linarith) eqv51 hSubmod_9 hIndepEq_15.symm
    (hSubmod_16.trans (by linarith))
  have hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submodZMod_17 s.lamE ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [conjHEEq_2 eqv hE hSubmod_9]
    refine (distBd16 _ _).trans ((add_le_add hvAux ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := low hj h hS realAux_31 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
    refine (spanLeCard _ _).trans ?_
    rw [val3]
    linarith [lamEqLeLam (W := W) h hEImpl, mul_le_mul_of_nonneg_left (lamBd20 (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * hiN s.srMem s.lam)
    (h.lamBound_17.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) hLamBd4)) up
    (fun E E' hE => by simpa only [mul_smul] using distLeMul_27 hj hS.eqv hP (by linarith) s.lamE ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
      refine (spanLeCard _ _).trans ?_
      rw [mul_smul, val3 ρ]
      linarith [show radius (s.lam.toNNReal • entF W E) ≤ _ from lamEqLeLam h hE, mul_le_mul_of_nonneg_left (lamBound_19 (T := T) h hj hEImpl) ρ.coe_nonneg]) hν
  refine ⟨submodZMod_17 s.lamE ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩, fun E hE => ?_⟩
  have d₂ := opTgt h.powLamLe h.logBd27 eqv up hSubmod_9 hE.1
    ((addBd5 hSubmod_16 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.mulLeOne_3 (ϱ := s.lamE) (by rw [h.lamEqEqLam]; linarith [h.lamStrictBd])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end APF.ResGeo.ENNIsDns
end
end

section -- P.M88908
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ENNIsDns
/-- 借助整数运算证明 ex n j = ex n (j + 1) + 1 + 1。 -/ private theorem addEq_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
/-- 借助整数运算证明 ex n j = (ex n j - 1) + 1。 -/ private theorem valPos29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
/-- 借助整数运算证明 ex n j + 1 ≤ 2 * n + 51。 -/ private theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
/-- 给出 s.algMap n C₀ 的上界。 -/ private theorem addBound_181 (s : Sc) (n C₀ k : ℕ) : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
/-- 求出 √(s.lam ^ 2 / s.matZMod (2 * a)) 的等价表达式。 -/ private theorem lamEq_22 {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.matZMod (2 * a)) = s.erA a * s.lam := by
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  have := h.lamStrictBd
  rw [(h.matrixZModEqPow _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.erA; positivity), Sc.erA, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
/-- 逐步推得模整数环的比较关系。 -/ theorem arithmeticSubIff_13 : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F), sm7 T j δ yo →
    PderivGt T s j δ (s.logLeRk2 n C₀ (ex n j)) yo → SubmodZModIndepLamData T j (10 * δ + 1) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀)] with s num mulEqCard p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.logBound_75 (sumLeCard n j)
  have subMemQ := fun (Y : MSS → ZMod (s.logLeRk2 n C₀ (ex n j))) hY =>
    (mulEqCard _ Y (by rw [valPos29 n j]; exact addBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub14, -⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) sub14.1
    exact dist_nonneg.trans (hS.up E' E (finLI eAux sub14 hElim_2))
  refine ⟨fun X V hX hi hV => (distLeAdd_7 h hj hq hS hP subMemQ ?_ hX hi hV).trans (by linarith),
    fun X E hu => (distLeAdd_10 h hj hq hS hP subMemQ ?_ hu).trans (by linarith)⟩
  · exact h.addBd22 (by exact_mod_cast NeZero.pos _) (by rw [addEq_187 hj]; exact h.ratio _)
  · rw [valPos29 n j]
    exact_mod_cast h.powBoundAux_144 _
/-- 利用单调性证明与模整数环有关的存在性结论。 -/ theorem existsSubIffIsDense (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))),
    sm7 T j (s.erA a * s.lam) yo → SubmodZModIndepLamData T j (s.erA a * s.lam) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo → LocU (pairV X X') →
    let v := stabProj X' (APF.RMA.box (s.matZMod r • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))
    radius (polyIff v) ≤ s.erA a * s.lam →
    ∃ yh, SubmodSubmodCondCond T j (s.erA a' * s.lam) yh ∧ ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist v (yh E) ≤ s.erA a' * s.lam := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (r + (2 * r + 1) + 1), antitoneBd,
    powBdA19 10 r (a' + 1), powBdA19 30 (2 * r + 1) r, powBdA19 5 0 a']
    with s num mulEqCard one ⟨pos, anti, _⟩ lin distBd4 last p W _ T j hj yo X X' hS hP hu v hvAux
  have h := num p
  have hl := h.lamStrictBd
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  obtain ⟨E₀, eqvAux_53, hSubmodDistinct_4⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) (indepIff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow r
  have e₁ : 10 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)) ≤ s.erA (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.erA (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.erA (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.matZMod r * s.lam * s.t) * (5 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.erA (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.erA (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.erA r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.erA, Sc.erA]; ring
  obtain ⟨yh, hM, hd⟩ := eval8 h hj (h.logBound_75 (sumLeCard n j)) (h.powBoundAux_144 _) (h.powLeAdd_5 _) ρ₁ one e₁ e₂
    (lamEq_22 h (a' + 1)).le hS hP hu eqvAux_53 hSubmodDistinct_4 hvAux
  have fin : 5 * (s.erA (a' + 1) * s.lam) ≤ s.erA a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
/-- 选取 r 使 FilterPrimesPrimes s E₀ (lieLeNorm X')。 -/
theorem distLeLam_4 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))) (V : MSS → ℤ),
    LocU X' → Indep X' V → MatPosBits s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box (s.matZMod r • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ s.erA a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (a' + 1), powBdA19 4 0 a',
    evalE9 1 (2 * (a' + 1))] with s num mulEqCard one last hρ p W _ T j hj X' V hX hi hV hm
  have h := num p
  obtain ⟨X₀, eAux_3, hSubmodDistinct_5⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) hX).2 p
  obtain ⟨L₀, eA2, hSmNe3⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundAux_87] : ((p.1 : ℕ) : ℝ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1))
  have hmqAux : (s.logLeRk2 n C₀ (ex n (j + 1)) : ℝ) / s.logLeRk2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.hJBound]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.logLeRk2 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, dist12, hd⟩ := maxIdealId2 h (T := T) hj (h.hLogBd14 _ (sumLeCard n (j + 1))) (h.powBoundAux_144 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmqAux eAux_3 hSubmodDistinct_5 eA2 hSmNe3
  refine ⟨E₀, dist12, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lamStrictBd.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [lamEq_22 h]
  linarith
/-- 选取 E₁、E₂ 使 LocU (pairV E₁ E₂)。 -/ theorem smBd5 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (x x' : (MSS → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MSS → ℤ) (Q : ℤ) (E' : MSS → ZMod ((p.1 : ℕ) ^ n)),
    CtrEqv x → CtrEqv x' → Le x (entF W) → Le x' (entF W) → Loc X → Loc Y → MatPosBits s n C₀ (fun ω => X ω + Q * Y ω) →
    LocU E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ s.tiA c := by
  filter_upwards [subIff12 n h₀, lamBd11 (c + 1), lamBd4 8 0 c, cLeLam 1]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eAux hi hSmNe2
  obtain ⟨L₀, eA2, hSmNe3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := symNe (num p) hx hx' le eA2 hSmNe3 eAux hi hSmNe2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valNonneg23 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end APF.ResGeo
end
end

section -- P.M98613
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ENNIsDns
variable [Arithmetic.AbsCast.srA]
open RMA
/-- 借助整数运算证明 s.lam ^ c * zilberHeights s ≤ s.tiA c。 -/ theorem Arithmetic.AbsCast.lamBd11 (c : ℕ)
    (hAddLeAr : 4 * c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, s.lam ^ c * zilberHeights s ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.nLeLam c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h h0
  clear hAddLeAr
  exact h _ _ (by positivity) le_rfl le_rfl
/-- 在给定条件下推出 PowSqLe s n C₀ p.1。 -/ theorem Arithmetic.AbsCast.subIff12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J, PowSqLe s n C₀ p.1 := by
  filter_upwards [Arithmetic.AbsCast.cBd 10 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalEqDep (n + 1) (Arithmetic.AbsCast.addLeSr n),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd11 3 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.cLeLam 16 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.mulLePow2 n (by omega : 1 ≤ C₀),
    Arithmetic.AbsCast.evalE9 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (Arithmetic.AbsCast.addLeSr4 n C₀) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep ((n + 4) * C₀ + 21) (Arithmetic.AbsCast.addLeSr7 n C₀)]
    with s hJA ⟨ht, htlAux, hLamEqDivEqMulInv⟩ hn hsq hκ exp148 ⟨_, hMulEqBy_2, hbase⟩ diffExp hc p
  set b : ℝ := (s.algMap n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have isCM4 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b := isCM4.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have htLeRk : ∀ k, (s.logLeRk2 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.logLeRk2, hb]
  have hbkAux : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJA, ht, hn, htlAux, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.tiA 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * zilberHeights s ≤ s.lam * s.lam ^ 2 * zilberHeights s := by gcongr; exact valNonneg23 s
      _ = s.lam ^ 3 * zilberHeights s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.logLeRk2 n C₀ k) ≤ Real.log (b ^ (k + 1)) := Real.log_le_log (by rw [htLeRk]; positivity) (by rw [htLeRk, pow_succ]; nlinarith [hbkAux k])
      _ = (k + 1) * s.logSubIff n C₀ := by rw [Real.log_pow, Sc.logSubIff]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [htLeRk, htLeRk, pow_succ b]
    nlinarith [hbkAux k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkAux k))]
  · rw [htLeRk, pow_succ b]
    nlinarith [hbkAux k]
section
variable {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p)
include h
end
end
end
end

section -- P.M20377
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA ENNIsDns
/-- 借助整数运算证明 ex n j = ex n (j + 1) + 1 + 1。 -/ private theorem absoluteAddEq_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
/-- 借助整数运算证明 ex n j = (ex n j - 1) + 1。 -/ private theorem absoluteValPos29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
/-- 借助整数运算证明 ex n j + 1 ≤ 2 * n + 51。 -/ private theorem absoluteSumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
/-- 给出 s.algMap n C₀ 的上界。 -/ private theorem absoluteAddBound_181 (s : Sc) (n C₀ k : ℕ) : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
/-- 求出 √(s.lam ^ 2 / s.matZMod (2 * a)) 的等价表达式。 -/ private theorem absoluteLamEq_22 {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.matZMod (2 * a)) = s.erA a * s.lam := by
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  have := h.lamStrictBd
  rw [(h.matrixZModEqPow _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.erA; positivity), Sc.erA, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
/-- 逐步推得模整数环的比较关系。 -/ theorem Arithmetic.AbsCast.arithmeticSubIff_13
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F), sm7 T j δ yo →
    PderivGt T s j δ (s.logLeRk2 n C₀ (ex n j)) yo → SubmodZModIndepLamData T j (10 * δ + 1) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [Arithmetic.AbsCast.subIff12 n h₀, Arithmetic.AbsCast.arSubIff n (by omega : 1 ≤ C₀)] with s num mulEqCard p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.logBound_75 (absoluteSumLeCard n j)
  have subMemQ := fun (Y : MSS → ZMod (s.logLeRk2 n C₀ (ex n j))) hY =>
    (mulEqCard _ Y (by rw [absoluteValPos29 n j]; exact absoluteAddBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub14, -⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) sub14.1
    exact dist_nonneg.trans (hS.up E' E (finLI eAux sub14 hElim_2))
  refine ⟨fun X V hX hi hV => (distLeAdd_7 h hj hq hS hP subMemQ ?_ hX hi hV).trans (by linarith),
    fun X E hu => (distLeAdd_10 h hj hq hS hP subMemQ ?_ hu).trans (by linarith)⟩
  · exact h.addBd22 (by exact_mod_cast NeZero.pos _) (by rw [absoluteAddEq_187 hj]; exact h.ratio _)
  · rw [absoluteValPos29 n j]
    exact_mod_cast h.powBoundAux_144 _
/-- 利用单调性证明与半径有关的存在性结论。 -/ theorem Arithmetic.AbsCast.existsSubIffIsDense (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 6 * a' + 9 ≤ Arithmetic.AbsCast.srA.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))),
    sm7 T j (s.erA a * s.lam) yo → SubmodZModIndepLamData T j (s.erA a * s.lam) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo → LocU (pairV X X') →
    let v := stabProj X' (APF.RMA.box (s.matZMod r • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))
    radius (polyIff v) ≤ s.erA a * s.lam →
    ∃ yh, SubmodSubmodCondCond T j (s.erA a' * s.lam) yh ∧ ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist v (yh E) ≤ s.erA a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [Arithmetic.AbsCast.subIff12 n h₀, Arithmetic.AbsCast.arSubIff n (by omega : 1 ≤ C₀),
    Arithmetic.AbsCast.oneLeLam_2 (r + (2 * r + 1) + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.powBdA19 10 r (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.powBdA19 30 (2 * r + 1) r (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.powBdA19 5 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s num mulEqCard one ⟨pos, anti, _⟩ lin distBd4 last p W _ T j hj yo X X' hS hP hu v hvAux
  clear hAddLeArith_2
  have h := num p
  have hl := h.lamStrictBd
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  obtain ⟨E₀, eqvAux_53, hSubmodDistinct_4⟩ := (mulEqCard _ X' (absoluteAddBound_181 s n C₀ _) (indepIff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow r
  have e₁ : 10 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)) ≤ s.erA (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.erA (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.erA (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.matZMod r * s.lam * s.t) * (5 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.erA (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.erA (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.erA r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.erA, Sc.erA]; ring
  obtain ⟨yh, hM, hd⟩ := eval8 h hj (h.logBound_75 (absoluteSumLeCard n j)) (h.powBoundAux_144 _) (h.powLeAdd_5 _) ρ₁ one e₁ e₂
    (absoluteLamEq_22 h (a' + 1)).le hS hP hu eqvAux_53 hSubmodDistinct_4 hvAux
  have fin : 5 * (s.erA (a' + 1) * s.lam) ≤ s.erA a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
/-- 选取 r 使 r = 2 * a' + 2。 -/ theorem Arithmetic.AbsCast.distLeLam_4 (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.AbsCast.srA.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))) (V : MSS → ℤ),
    LocU X' → Indep X' V → MatPosBits s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box (s.matZMod r • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ s.erA a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff12 n h₀, Arithmetic.AbsCast.arSubIff n (by omega : 1 ≤ C₀),
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.powBdA19 4 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 1 (2 * (a' + 1)) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s num mulEqCard one last hρ p W _ T j hj X' V hX hi hV hm
  clear hAddLeArith_2
  have h := num p
  obtain ⟨X₀, eAux_3, hSubmodDistinct_5⟩ := (mulEqCard _ X' (absoluteAddBound_181 s n C₀ _) hX).2 p
  obtain ⟨L₀, eA2, hSmNe3⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundAux_87] : ((p.1 : ℕ) : ℝ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1))
  have hmqAux : (s.logLeRk2 n C₀ (ex n (j + 1)) : ℝ) / s.logLeRk2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.hJBound]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.logLeRk2 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, dist12, hd⟩ := maxIdealId2 h (T := T) hj (h.hLogBd14 _ (absoluteSumLeCard n (j + 1))) (h.powBoundAux_144 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmqAux eAux_3 hSubmodDistinct_5 eA2 hSmNe3
  refine ⟨E₀, dist12, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lamStrictBd.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [absoluteLamEq_22 h]
  linarith
/-- 选取 E₁、E₂ 使 LocU (pairV E₁ E₂)。 -/ theorem Arithmetic.AbsCast.smBd5 (c : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (x x' : (MSS → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MSS → ℤ) (Q : ℤ) (E' : MSS → ZMod ((p.1 : ℕ) ^ n)),
    CtrEqv x → CtrEqv x' → Le x (entF W) → Le x' (entF W) → Loc X → Loc Y → MatPosBits s n C₀ (fun ω => X ω + Q * Y ω) →
    LocU E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.subIff12 n h₀, Arithmetic.AbsCast.lamBd11 (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd4 8 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eAux hi hSmNe2
  clear hAddLeAr
  obtain ⟨L₀, eA2, hSmNe3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := symNe (num p) hx hx' le eA2 hSmNe3 eAux hi hSmNe2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valNonneg23 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end
end
end

section -- P.M00348
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section MvPBall
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 给出 dist z (BinFm.roundedTruncation R z) 的上界。 -/
theorem distBound_169 (hM : M.mass = 1) (R : ℕ) (z : M.F) : dist z (BinFm.roundedTruncation R z) ≤ dist z (z.truncate R) + 1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.truncate R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, BinFm.roundedTruncation] using L2F.distLeMul (θ := 0) one_pos (z.truncate R)
/-- 用行列式定义 dAux5。 -/ def dAux5 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : BinFm.Data M k where
  g v := BinFm.toZeroMat (c v : OnePoint K)
  det v := onePtNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePt h
  z v := BinFm.roundedTruncation R (z v)
  R _ := R
  int v := BinFm.rangeStep R (z v)
variable [Infinite K] {hM : M.mass = 1}
/-- 给出 D.saturatedFil.rHEqSupp 的上界。 -/
theorem powBoundAux_101 (hM : M.mass = 1) {k : ℕ} (D : BinFm.Data M k) : D.saturatedFil.rHEqSupp ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := radius (D.saturatedFil.fiber (0, 1))
  have fib : ∀ p ≠ 0, radius (D.saturatedFil.fiber p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (valNN _) (valNN _), ← D.saturatedFil.pow8 hp, ← D.saturatedFil.pow8 pt]
  have con : ∀ v, D.saturatedFil.matUnder (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (BinFm.limLeMat (D.det v) D.saturatedFil _ _ (D.int v)).2.trans ((le_abs_self _).trans ((matLeMul _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((leBotIffLtCeil (D.int v)).filterLeB hM).1 (valNN _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.oneInftyEq
  rw [BinFm.Data.TotalTop, D.saturatedFil.pow8 pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← BinFm.Data.sumR] at sum
  nlinarith [sq_nonneg (D.sumR - 2 * N)]
/-- 构造满足乘方条件的 h。 -/ theorem toRealDistinct_2 (L : SubHom M hM) {k : ℕ} (D : BinFm.Data M k) : ∃ h : L2F L.S,
    (∀ s, L.evalEq_14 s h = D.saturatedFil.fiber (s, 1)) ∧ StepH h D.sumR ∧ L.stepSub_2 h ≠ ∞ ∧ (L.stepSub_2 h).toReal ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.evalEq_14 s h = D.saturatedFil.fiber (s, 1) := fun s => L2F.ext (funext (ev s))
  refine ⟨h, fib, (L.stepCondIff 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact leBotIffLtCeil (D.oneInfty (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (powBoundAux_101 hM D)))
end MvPBall
/-- 选取 χ 使 StepH χ R。 -/ theorem existsRootLam {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : SubHom M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).truncate R) ≤ τ)
    (hβ : ∀ s, dist (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : L2F L.S, StepH χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ k * R ^ 2 / 4 ∧ ∀ s : ℤ, dist (L.evalEq_14 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := dAux5 _ hc R fun v : Fin k => Φ (v : ℕ)
  have dEqAdd : (D.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, D, dAux5]
  obtain ⟨h, fib, range, fin, dg⟩ := toRealDistinct_2 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [dEqAdd, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.mulEq_109]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.mulEq_109, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [dEqAdd]; ring)
  · have evalBd : dist (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s) (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤ k * (τ + 1) := by
      refine (distBd19 p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (distBound_169 hM R _).trans (add_le_add_left (clip _) 1)
    have aMemU_2 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.evalEqEq_8, fib, ← rangeBdOnePtEq p hc hM D (fun _ => rfl) s, aMemU_2, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s)
      (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]
end APF.ResGeo.InjNat
end
end

section -- P.M25528
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ShareSmul
variable [Arithmetic.AbsCast.srA]
open RMA ENNIsDns
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : PairComm s m q q')
include h
end Box
/-- 逐步推得 7 ≤ (p.1 : ℕ)。 -/
theorem Arithmetic.AbsCast.arithmeticSubIff_9 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [Arithmetic.AbsCast.cBd 7 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
/-- 清除分母后证明关于乘方的断言。 -/ theorem Arithmetic.AbsCast.arithmeticSubIff_10 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J,
    SrLam ((p.1 : ℕ) ^ n) s.lam s.srMem (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [Arithmetic.AbsCast.lamBd2, Arithmetic.AbsCast.nLeLam 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep (n * (C₀ + 1)) (Arithmetic.AbsCast.addLeSr2 n C₀),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 80 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with
    s ⟨ht, htlAux, hLamEqDivEqMulInv⟩ binBd hn hl h80 hJA p
  have hJ0Aux : 0 < s.J := by linarith
  have hAlgNeZero : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have hMatEval : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have existsNeZeroInjective : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hAlgNeZero.le, by unfold Sc.srMem; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, existsNeZeroInjective⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := binBd _ _ (by positivity) share (existsNeZeroInjective.trans (by linarith))
    rw [Sc.tiA, pow_one, pow_one, ← le_div_iff₀' hAlgNeZero] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
/-- 利用单调性证明乘方的比较关系。 -/ theorem Arithmetic.AbsCast.kLtPow (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    PairComm s ((p.1 : ℕ) ^ n) (s.logLeRk2 n C₀ k') (s.logLeRk2 n C₀ k) := by
  filter_upwards [Arithmetic.AbsCast.arSubIff n (C₀ := C₀) (by omega), Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.cBd 18 (Arithmetic.AbsCast.xLeSr (by norm_num))] with
    s mulEqCard ⟨_, _, base⟩ hJA p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.algMap n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have powBd65 : ∀ i, 1 ≤ i → s.algMap n C₀ ≤ s.logLeRk2 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.leLeftLamLe _ _ _, s.leLeftLamLe _ _ _, fun X hX => (mulEqCard _ X (powBd65 k' (by omega)) hX).2 p,
    fun Y hY => (mulEqCard _ Y (powBd65 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.logLeRk2 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.logLeRk2, Sc.logLeRk2]
    push_cast
    have pow : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.algMap n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.algMap n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.algMap n C₀ : ℝ) ^ k * s.algMap n C₀ := by gcongr
      _ ≤ (s.algMap n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end
end
end

section -- P.M99457
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA ShareSmul
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Γ : Type} [W.IsDense]
/-- 逐步推得 √x ≤ s.erA b * s.lam。 -/ private theorem Arithmetic.AbsCast.lamBound_31 (c : ℝ) (b : ℕ)
    (hT : c ≤ Arithmetic.AbsCast.srA.T) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ x : ℝ,
    x ≤ c * s.t * s.erA (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.erA b * s.lam := by
  filter_upwards [Arithmetic.AbsCast.powBdA19 c 1 (2 * b) hT, Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.erA b ^ 2 = s.erA (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
/-- 选取 a 使 a = 2 * a' + 4。 -/ theorem Arithmetic.AbsCast.distLePolyIff (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 5 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n →
    ∀ B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)), ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E)) ≤ 1) ∧
      (radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ s.erA a * s.lam →
        sm7 T j (s.erA a' * s.lam) (locA3 B.smZMod5 (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_9 h₀, Arithmetic.AbsCast.arithmeticSubIff_10 n C₀, Arithmetic.AbsCast.kLtPow n h₀,
    Arithmetic.AbsCast.lamBd2, Arithmetic.AbsCast.lamBound_31 40 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.powBdA19 3 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.oneLeLam_2 (2 * (a' + 1) + 1 + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hp ok sz ⟨ht, htlAux, _⟩ root last one one' p W _ T j hj B
  clear hAddLeArith_2
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := distLeLam (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [dimA] at opTgt main
  refine ⟨z, sr8, fun E hE => (opTgt E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.erA (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
/-- 选取 a 使 a = 4 * a' + 10。 -/ theorem Arithmetic.AbsCast.polynomialIffLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 4 * a' + 11 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n →
    ∀ (B : Box (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (s.logLeRk2 n C₀ 1)) (δ : ℝ) (yh), SubmodSubmodCondCond T j δ yh → ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) → dist z (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erA a * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ s.erA a * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))) ≤ s.erA a * s.lam →
        ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) → dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) (T.q j E) ≤ s.erA a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_9 h₀, Arithmetic.AbsCast.arithmeticSubIff_10 n C₀, Arithmetic.AbsCast.kLtPow n h₀,
    Arithmetic.AbsCast.lamBd2, Arithmetic.AbsCast.lamBound_31 320 b (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBound_31 572 c (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.powBdA19 17 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.oneLeLam_2 (2 * b + 1 + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalEqDep (2 * √(n + 1)) (Arithmetic.AbsCast.addLeSubring_12 n)] with
    s hp ok sz ⟨ht, htlAux, _⟩ root algebraMapEqZero_3 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear hAddLeArith_2
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := lamLeSubmodZMod (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, dimA] at opTgt main
  refine ⟨z, sr8, fun E₁ E₂ h₁ h₂ => (opTgt E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.erA (2 * b + 1 + 1) * s.lam with hx
  have idealQuotient : x ≤ s.erA b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have pointSubmod_2 : s.erA b * s.lam ≤ s.erA c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have isSymmOneUnivEq : s.erA b * s.lam ≤ s.lam * s.t := by
    have : s.erA b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := algebraMapEqZero_3 (22 * (s.erA b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.erA b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.erA b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hMulLeMulOfNonnegRightEq_24 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hMulLeMulOfNonnegRightEq_24
  linarith
end
end
end

section -- P.M02445
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 改写后证明 suppMonomialD3 hM N D.z s = (D.h hM).fiber s。 -/
theorem oneSmulEq_2 {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (hM : M.mass = 1) {k : ℕ} (D : BinFm.Data M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = BinFm.toZeroMat (N v)) {s : K × K} (hs : s ≠ 0) : suppMonomialD3 hM N D.z s = (D.h hM).fiber s :=
  suppMonomialEq hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
/-- 用Fin定义 mat228。 -/ def mat228 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
/-- 求出 BinFm.toZeroMat (onePt2 K v) 的等价表达式。 -/ theorem matrixEq_237 (K : Type) [Field K] (v : Fin 3) : BinFm.toZeroMat (onePt2 K v) = matZ K (mat228 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [onePt2, BinFm.toZeroMat, mat228, matZ]
/-- 化简后得到 (mat228 v).det = 1。 -/ theorem matrixEqOne_34 (v : Fin 3) : (mat228 v).det = 1 := by
  fin_cases v <;> simp [mat228]
/-- 化简后得到 maxAbs (mat228 v) ≤ 1。 -/ theorem matLeOne (v : Fin 3) : maxAbs (mat228 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [mat228]
/-- 证明 ((0, 1) : K × K) 非零。 -/ theorem valueNeZero_108 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
variable {A : AGG} {Γ : Type} {Z : MSS → Γ} {I : Finset MAI} {l : ℝ≥0} {ρ : ℕ}
/-- 求出 A.reduceFil P (lab A.toGsGeo l Z) 的等价表达式。 -/ theorem labEq_8 (P : Nat.Primes) (h : Loc Z) : A.reduceFil P (lab A.toGsGeo l Z) = lab (A.res P) l Z := by
  rw [lab, AGG.resE, AGG.resEq_18 P (ResGeo.setoidKer h), lab]
/-- 求出 A.reduceFil P (mat12 ρ y) 的等价表达式。 -/ theorem resEqMatrix_2 (P : Nat.Primes) (y : A.M.F) : A.reduceFil P (mat12 ρ y) = mat12 ρ (A.reduceFil P y) := by
  rw [mat12, mat12, AGG.res10, AGG.resEq_24]
/-- 分情况证明半径的比较关系。 -/ theorem labBound {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (hl : l ≠ 0) (h : DependsOn Z (I : Set MAI)) :
    A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) ∧ d.D (mat12 ρ (lab A.toGsGeo l Z)) ≤ C * (RMA.radius (lab A.toGsGeo l Z) + 1) ∧
    ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((mat12 ρ (lab A.toGsGeo l Z)).step a) := by
  have on := PathP.zeroLeOneMove (ResGeo.dependsIffInr.1 h)
  have hcovA := on.evalIff (ξ := l) (by positivity)
  rw [lab, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.filterLoc _ 1 0 one_pos ρ ⟨I, hcovA⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [mat12, L2F.stepE]
  split_ifs
  exacts [SMS.GeneratedBy.top _, .gen ⟨_, _, ⟨I, hcovA⟩, hcovA, rfl⟩, .bot _]
/-- 改写后证明关于A.IsFinGenerated的断言。 -/ theorem lab_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (h : Loc Z) : A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [lab, RMA.valEqZero3]
    exact (AGG.IsFinGenerated.aevalIff.inlBd 0 one_pos).inlLeDist ρ
  · exact (labBound hA hl h.choose_spec).1
/-- 逐步推得半径的比较关系。 -/ theorem massBound {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.IsFinGenerated (y v))
    (hρ : ∀ v, BinFm.IntStep (y v) ρ) (P : Nat.Primes) : RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)) ≤
      RMA.radius (evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) (fun v => A.reduceFil P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := equivFinE (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
    fun v => AGG.suppRes P (hρ v)
  let E : AGG.SuppDeg A 3 := ⟨D, mat228, fun v => (hg v).trans (matrixEq_237 ℚ v), matrixEqOne_34, hf, 1, matLeOne⟩
  obtain ⟨evalA2, h0, -, hP⟩ := hA.goodReduction E
  have completionE := (hP P D' ⟨fun v => (hg' v).trans (matrixEq_237 _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (valueNeZero_108 ℚ) (valueNeZero_108 _)
  rw [← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), ← oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), hz'] at completionE
  rw [evalEqMonomial (A.res P).mass P injectiveOnePoint fun v => ⟨ρ, AGG.suppRes P (hρ v)⟩]
  exact le_of_sq_le_sq (completionE.ge.trans' (by linarith [h0 P])) (valNN _)
end APF.Ultralimits
end
end

section -- P.M18668
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} (S : IndepH R)
/-- 证明 (0 : ℝ) < S.lam i。 -/ theorem lamStrictBd : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU).eventually_gt_atTop 0
/-- 利用单调性证明极限的等式。 -/ theorem tendstoGtLam_31 : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have pow := (tendsto_rpow_neg_atTop (y := 19 / 20) (by norm_num)).comp (UFTopUnif.tendstoFilter (R := R))
  refine squeeze_zero' ?_ ?_ pow
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi using by positivity
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0, S.lamLeExp.filter_mono R.hU] with i hi h
    rw [Function.comp, show -(19 / 20 : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub_one hi.ne']
    gcongr
variable {S} {ρ : ℕ → ℕ} {c : ℝ}
/-- 构造满足极限条件的 q。 -/ theorem tendstoGtLam_28 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  refine ⟨_, tendstoTendstoGt R.U (C := c) ?_⟩
  filter_upwards [h, lamStrictBd S] with i h hl
  rwa [abs_of_nonneg (by positivity), div_le_iff₀ hl]
/-- 逐步推得对数的等式。 -/ theorem tendstoGtLog_22 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have lim := (tendstoGtLam_31 S).const_mul c
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0, h] with i hi h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Real.log_le_self (Nat.cast_nonneg _)).trans h) hi.le
/-- 利用单调性证明极限的等式。 -/ theorem tendstoGtLam_16 (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => log7 C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨q, hq⟩ := tendstoGtLam_28 h
  have log : Tendsto (fun i => Real.log (2 * k * ρ i : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtLog_22 (S := S) (c := 2 * k * c) (h.mono fun i hi => by push_cast; rw [mul_assoc _ c]; gcongr)
  have const : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop UFTopUnif.tendstoFilter
  have lim := (((hq.pow 2).mul const).const_mul (C * k ^ 3)).add (((hq.pow 2).mul log).const_mul (C * k ^ 2))
  simp only [mul_zero, add_zero] at lim
  refine lim.congr fun i => ?_
  rw [log7]
  push_cast
  ring
/-- 给出 ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) 的上界。 -/ theorem lamBd12 (S : IndepH R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamStrictBd S] with i hl
  have one : (1 : ℝ) ≤ S.lam i := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.1 hl)
  have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end

section -- P.M87873
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {M : FMS.{0} ℚ} {a c : ℕ}
/-- 改写后证明 RMA.radius z ≤ ρ。 -/ private theorem lowPowBoundLe (hM : M.mass = 1) {z : M.F} {ρ : ℕ} (h : BinFm.IntStep z ρ) : RMA.radius z ≤ ρ := by
  obtain ⟨-, low, high⟩ := suppMonomialIff.2 h
  have sq := L2F.powBd60 low high
  rw [show APF.totalRank (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (valNN z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq
/-- 用矩阵定义 castEqV。 -/ def castEqV (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, BinFm.IntStep (z v) (ρ v)) :
    BinFm.Data M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  pairwise_point_ne v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h
variable (ha : 0 < a) (hac : a < c)
/-- 求出 (fun v => (castEqV ha hac z ρ h).g v 0) 的等价表达式。 -/ theorem finCasesGt_3 (z : Fin 4 → M.F) (ρ h) : (fun v => (castEqV ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl
/-- 化简后得到 (castEqV ha hac z ρ h).saMvP (1, -1)。 -/ theorem finCasesSupportMonom (z : Fin 4 → M.F) (ρ h) : (castEqV ha hac z ρ h).saMvP (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [BinFm.Data.degNeEval, castEqV, this.ne']
/-- 逐点验证半径的比较关系。 -/
theorem onePointBound (hM : M.mass = 1) {z₀ z₁ existsEqNegOfNatSmul y : M.F} (ρ) (h : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (ρ v)) :
    RMA.radius ((castEqV ha hac _ ρ h).rHBd (1, -1)) ≤ RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have rangeInt : ∀ v : Fin 3, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have rev3 : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, BinFm.IntStep.aevalIff.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := equivFinE (injectiveOnePoint (K := ℚ)) rangeInt
  have drop : (castEqV ha hac _ ρ rev3).saturatedFil.fiber (1, -1) = D.saturatedFil.fiber (1, -1) := by
    have e := BinFm.natAbs4 D (castEqV ha hac _ ρ rev3) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [castEqV, onePt2, BinFm.toZeroMat]
    · rw [hz]
      fin_cases v <;> simp [castEqV]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : RMA.radius (D.saturatedFil.fiber (1, -1)) = RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) := by
    have e : suppMonomialD3 hM (onePt2 ℚ) D.z (1, -1) = D.saturatedFil.fiber (1, -1) := suppMonomialEq hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact dataEqHsEq hM injectiveOnePoint (fun v => ⟨_, rangeInt v⟩) p0 (by simp)
  have evalBd := BinFm.distBd11 (castEqV ha hac _ ρ h) (castEqV ha hac _ ρ rev3) rfl (1, -1) p0
  rw [drop, BinFm.Data.stepVarEq _ (finCasesSupportMonom ha hac _ ρ h)] at evalBd
  have sum : ∑ v, dist (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![z₀, z₁, existsEqNegOfNatSmul, 0] v) = RMA.radius y := by
    simp [Fin.sum_univ_four, RMA.radius]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left evalBd _)
/-- 化简后得到关于和式的断言。 -/ theorem supportMonom_32 (z : Fin 4 → M.F) (ρ h) :
    BinFm.IntStep ((castEqV ha hac z ρ h).rHBd (1, -1)) (∑ v, ρ v) :=
  BinFm.Data.stepVarEq _ (finCasesSupportMonom ha hac z ρ h) ▸ (castEqV ha hac z ρ h).oneInfty (by simp)
/-- 选取 h' 使 A.IsFinGenerated h'。 -/ theorem supportMonomLeSupp {A : AGG} {d : ArakDeg A} {C : ℝ} (hubAux : d.SuppMonomialH C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ existsEqNegOfNatSmul y : A.M.F} {ρ₀ ρ₁ : ℕ} (hOneBound_25 : 1 ≤ ρ₀) (hSizeLePow : 1 ≤ ρ₁)
    (fin : ∀ v, A.IsFinGenerated (![z₀, z₁, existsEqNegOfNatSmul, y] v)) (int : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : AGG.CharZeroInj A) : ∃ h' : A.M.F, A.IsFinGenerated h' ∧ BinFm.IntStep h' (3 * ρ₀ + ρ₁) ∧
      RMA.radius h'.negShift ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.suppLog ν y + A.mvP4 a y z₀ + A.mvP4 b y z₁ + A.mvP4 c y existsEqNegOfNatSmul + d.logBd16 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (RMA.radius y.negShift * (RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y) +
          9 * ρ₁ ^ 2) + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - d.suppLog ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, isRelBind⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have lab := range ▸ supportMonom_32 ha hac _ _ int
  have isMaxIffAlgMap := L2F.rBd2 (L := A.M.Sub Unit) A.mass ((castEqV ha hac _ _ int).rHBd (1, -1))
  refine ⟨_, AGG.imSubset _ fin _, lab, isMaxIffAlgMap.trans (lowPowBoundLe A.mass lab), fun hν => ?_⟩
  have ub := hubAux a b c (castEqV ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc isRelBind hOneBound_25 hSizeLePow fin rfl (finCasesGt_3 ha hac _ _ int) hν
  rw [show (castEqV ha hac _ _ int).sumR = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (isMaxIffAlgMap.trans (onePointBound ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (valNN y.negShift))
  refine ub.trans ?_
  change _ * RMA.radius y.negShift * _ + _ + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - _ + _ ≤ _
  linarith
end APF.Ultralimits
end
end

section -- P.M94976
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsBigAsymptotics
open RMA
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 逐步推得S.SuccH的等式。 -/ theorem mat149 {w₁ w₂ v₁ v₂ : S.TorH} (h : S.SuccH w₁ w₂) (h' : S.SuccH v₁ v₂) :
    S.SuccH (fun p => (APF.RMA.box (w₁ p) (v₁ p))) fun p => (APF.RMA.box (w₂ p) (v₂ p)) := IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((RMA.distBd _ _ _ _).trans (le_abs_self _)))) (h.add h')
/-- 化简后得到S.SuccH的等式。 -/ theorem rootFilterPrimesGt {Z : Unit → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(ResGeo.H fun ω => E p () ω - E' p () ω)) =o[R.filterPrimes] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendstoGtFilterPrimes h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.filterPrimes).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.lam3, h.1, h'.1] with p hζ hE hEImpl
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (singleSumEqSingleGt hE) (singleSumEqSingleGt hEImpl)).trans_eq ?_
  push_cast
  ring
variable {E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
/-- 改写后证明极限的等式。 -/ theorem tendstoGtMatrix_12 (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a b) :
    Tendsto (fun p => RMA.cPair (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n κ x y * b y = (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, ofApplyEqRange σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _).congr' ?_
  filter_upwards [S.lam3, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.mvPolynomialIff p.1), mul_div_assoc, Function.comp_apply]
/-- 证明 (0 : ℝ) < S.lam p.1。 -/ theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  (R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)).mono fun _ h => one_pos.trans_le h
/-- 构造满足半径条件的 c。 -/ theorem filterPrimesLeLam (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterPrimes, RMA.radius (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendstoGtMatrix_12 hE a a).eventually_le_const (lt_add_one _), lamStrictBd (S := S)] with p hp pos
  rw [RMA.matEqPow, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)
/-- 选取 x 使 S.InlH y x.1。 -/ theorem filterE2 {y : ℕ → S.A.M.F} (adm : S.IntLog y) (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {a}
    (opTgt : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.InlH y x.1 := by
  obtain ⟨c, hc⟩ := filterPrimesLeLam (S := S) hE a
  obtain ⟨x, rep⟩ := adm.idealBd2 ⟨1 + c, by
    filter_upwards [primeLtOne (hc.and (opTgt.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← AGG.res3 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [primeLtOne ((S.lam3.and hE).and
    ((hc.and (opTgt.def (show 0 < ε / 3 by positivity))).and (lamStrictBd (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := distLePow_20 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := distBound_109 (S.A.reduceFil P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [L2F.dist58 (AGG.resEq_20 P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith
end APF.Ultralimits.IsBigAsymptotics
end
end
