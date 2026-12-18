import Conjectures.Goldbach.AlreadSlopeTwo.UnipotentAverages2
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds4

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

/-! 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 比较相邻层上的距离，并说明不同尺度下单步估计的适用条件。 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 -/

section -- P.M61890
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ENNIsDns
variable [Arithmetic.Reg.srA]
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
variable {s : Sc} {C₀ : ℕ} (h : Arithmetic.Reg.PowSqLe s n C₀ p) {T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (MSS → ZMod q) → W.M.F} (hS : sm7 T j δ yo) {ρ : ℝ≥0}
include h hS
/-- 逐步推得平方根的等式。 -/ theorem Arithmetic.Reg.lamGtLamEq (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius (APF.RMA.box (ρ • T.q j E) (s.lamE • entF W E')) ≤ D)
    (hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submodZMod_17 s.lamE ρ yo E)) ≤ ν) :
    DistSm (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lamE • T.G (j + 1) E) (submodZMod_17 s.lamE ρ yo) := fun E' E hu => by
  obtain ⟨eAux, sub14, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have hIndepEq_74 := finLI eqv51 sub14 (indep2 iX (smInj2 _ _))
  obtain ⟨B, hComapEqHB, iMemRules⟩ := isRatLeSqrt (ZMod (p ^ n)) (eAux.1.evalEqZero hIndepEq_74.1)
  have eqvRefl := T.hLt2 j hj
  have hValEqValIff := posGt_3 hIndepEq_74
  set arRoth := mvPPoly2 X fun ω => -lieLeNorm E ω with hAlgCoeff
  have fWImpl : DetBy arRoth (pairV X E) := by rw [hAlgCoeff]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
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
    have submoduleZMod_2 : StabFix (pairV B₁ A) (s.lamE • entF W fun ω => A ω + B₁ ω) := submodMatrix_33 eqvSm uS (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) _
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
        (submodMatrix_33 eqvSm eqv51 (smInj _ _) _)).2.2, (entropyindep (mvPolyAux_1032.mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) (smInj _ _))).1, boxE,
        boxE]
  have i₀ : Indep (pairV B E') (pairV X E) := (iMemRules.elimA (iX.elimA hBddDeg2).2).1
  have u₀ := finLI hComapEqHB eAux (indep2 iMemRules (smInj _ _))
  obtain ⟨u₁, i₁⟩ : LocU (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) (pairV X E) :=
    shift (f := fun ω => (sm2 _ (lieLeNorm X) ω - E ω, E ω)) u₀ i₀ (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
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
  have wrap := (smLePow eqv51 (V := fun ω => -lieLeNorm E ω) (indep2 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) (m := (p : ℝ) ^ n)
    fun ω => by simpa using qBd E ω).trans realAux_31
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) (indepIff.1 u₁).1
    (shift (f := fun ω => ((arRoth ω).val : ZMod (p ^ n))) hComapEqHB hIndepEq_53 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))).1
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
  rw [b₁, statement_eq_proof_type, projMonoEq (Z' := pairV E' E) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((distBd12 _ _ _).trans exMatFull)) a₀).trans_eq (by ring))
/-- 以 ρ * (3 * δ + 1) 为上界。 -/
theorem Arithmetic.Reg.distLeAdd_13 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : SubmodZModIndepLamData T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : MSS → ZMod q} {X' : MSS → ZMod q'} {E : MSS → ZMod (p ^ n)}
    (eqv51 : LocU X) (sub14 : LocU E) (hi : Indep X (pairV E X')) (hat : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))) (submodZMod_17 s.lamE ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := lieLeNorm X') eqv51 hi (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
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
  have fVA : DetBy V (pairV E X') := by rw [hV]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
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
end
end
end

section -- P.M29148
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ENNIsDns
variable [Arithmetic.Reg.srA]
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Arithmetic.Reg.PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
/-- 给出 radius (s.lamE • entF W E) 的上界。 -/
theorem Arithmetic.Reg.lamEqLeLam {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (s.lamE • entF W E) ≤ s.lam * (Arithmetic.Reg.sumEv s) := by
  rw [val3, h.lamEqEqLam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.hLe_6])).2 h.lamStrictBd.le
  rw [radiusentropy hE.1, hE.H, ZMod.card]
  exact h.hLogLePow
include hj
omit [W.IsDense] in
/-- 以 2 * s.lam * (Arithmetic.Reg.sumEv s) 为上界。 -/
theorem Arithmetic.Reg.lamBound_19 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E) ≤ 2 * s.lam * (Arithmetic.Reg.sumEv s) := by
  rw [val3]
  refine mul_le_mul h.lamBound_17.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.hLe_6])).2 (valNN _)
    (by linarith [h.lamStrictBd])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.hPowEqMul j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.expBd2, h.addBd6, h.hLe_6]
omit [W.IsDense] in
/-- 给出 radius (T.q j E) 的上界。 -/
theorem Arithmetic.Reg.lamBd20 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (T.q j E) ≤ 2 * s.lam * (Arithmetic.Reg.sumEv s) := by
  refine (T.hLamBd j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lamStrictBd]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.hLe_6], by nlinarith [h.addBd6, h.hLe_6]⟩
/-- 选取 yh 使 SubmodSubmodCondCond T j (5 * ε) yh。 -/
theorem Arithmetic.Reg.distLeMul_74 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * (Arithmetic.Reg.sumEv s)) * (5 * (ρ * δ))) ≤ ε)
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
  have hlt : 0 ≤ s.lam * (Arithmetic.Reg.sumEv s) := mul_nonneg h.lamStrictBd.le (by linarith [h.hLe_6])
  have hlt' : s.lam * (Arithmetic.Reg.sumEv s) ≤ ρ * (s.lam * (Arithmetic.Reg.sumEv s)) := le_mul_of_one_le_left hlt hLamBd4
  have eqv : Eqv (submodZMod_17 s.lamE ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) := eqvSubmodZMod s.lamE ρ hS.eqv
  have up := submodZModSubmod_3 hj hS.eqv hP (by linarith) s.lamE ρ
  obtain ⟨E₁, hSubmod_9, hIndepEq_15, hSubmod_16⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iX.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eqvAux_53
  replace hSubmod_16 := hSubmod_16.trans hSubmodDistinct_4
  have d₁ := Arithmetic.Reg.distLeAdd_13 hj h hS (ρ := ρ) hq hP (by linarith [h.powBoundAux_87]) (by linarith) eqv51 hSubmod_9 hIndepEq_15.symm
    (hSubmod_16.trans (by linarith))
  have hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submodZMod_17 s.lamE ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [conjHEEq_2 eqv hE hSubmod_9]
    refine (distBd16 _ _).trans ((add_le_add hvAux ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := Arithmetic.Reg.lamGtLamEq hj h hS realAux_31 hρ (D := 3 * ρ * s.lam * (Arithmetic.Reg.sumEv s)) (fun E E' hE hEImpl => by
    refine (spanLeCard _ _).trans ?_
    rw [val3]
    linarith [Arithmetic.Reg.lamEqLeLam (W := W) h hEImpl, mul_le_mul_of_nonneg_left (Arithmetic.Reg.lamBd20 (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * hiN (Arithmetic.Reg.srMem s) s.lam)
    (h.lamBound_17.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) hLamBd4)) up
    (fun E E' hE => by simpa only [mul_smul] using distLeMul_27 hj hS.eqv hP (by linarith) s.lamE ρ hE)
    (D := 3 * ρ * s.lam * (Arithmetic.Reg.sumEv s)) (fun E E' hE hEImpl => by
      refine (spanLeCard _ _).trans ?_
      rw [mul_smul, val3 ρ]
      linarith [show radius (s.lam.toNNReal • entF W E) ≤ _ from Arithmetic.Reg.lamEqLeLam h hE,
        mul_le_mul_of_nonneg_left (Arithmetic.Reg.lamBound_19 (T := T) h hj hEImpl) ρ.coe_nonneg]) hν
  refine ⟨submodZMod_17 s.lamE ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩, fun E hE => ?_⟩
  have d₂ := opTgt h.powLamLe h.logBd27 eqv up hSubmod_9 hE.1
    ((addBd5 hSubmod_16 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.mulLeOne_3 (ϱ := s.lamE) (by rw [h.lamEqEqLam]; linarith [h.lamStrictBd])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end
end
end

section -- P.M65723
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ENNIsDns
variable [Arithmetic.Reg.srA]
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Arithmetic.Reg.PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hS : sm7 T j δ yo)
  (hP : PderivGt T s j δ q' yo)
  (mulEqCard : ∀ Y : MSS → ZMod q', LocU Y → ∃ E : MSS → ZMod (p ^ n), LocU E ∧ eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP mulEqCard
/-- 选取 X 使 LocU X。 -/ theorem Arithmetic.Reg.zModLeDist_2 {Δ : Type} {X₁ : MSS → ZMod q} {A : MSS → Δ} {Z : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ A)
    (hZImpl : DetBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (hmqAux : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : MSS → ZMod q) (E : MSS → ZMod (p ^ n)), LocU X ∧ LocU E ∧ Indep X (pairV E A) ∧ Indep E (pairV X₁ A) ∧
      dist (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j (mvPPoly2 E Z)))
        (APF.RMA.box (yo X) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j (mvPPoly2 E Z))) ≤ 3 * δ + 1 ∧
      dist (APF.RMA.box (yo X₁) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E)) (APF.RMA.box (yo X) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E)) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := isRatLeSqrt (ZMod q') (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₀, dist12, distLeMul2⟩ := mulEqCard Y hY
  obtain ⟨E, hE, hBddDeg2, hMap_81⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm Y)) iY (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) dist12
  have hat := hMap_81.trans distLeMul2
  have hIndepEqElim_2 : Indep X₁ (pairV (pairV E Y) A) := (hBddDeg2.elimA hi).2
  obtain ⟨eqv51, iX⟩ := indep7 (V := fun ω => -(p * lieLeNorm Y ω)) hX hIndepEqElim_2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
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
  have hIndepEq_35 := hP X Y E (finLI eqv51 hY (indep2 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])))) ⟨hE, hat.trans (by linarith)⟩
  have back : (mvPPoly2 X fun ω => p * lieLeNorm Y ω) = X₁ := funext fun ω => by simp [hAlgEqEval, mvPPoly2]
  rw [back] at hIndepEq_35
  refine ⟨X, E, eqv51, hE, indep2 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])), hIndepEq_25, ?_, hIndepEq_35⟩
  have u₁ := (indep7 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hZImpl ω ω' e]).1
  have lamSm := (indep7 (V := fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω) eqv51 iX fun ω ω' e => by
    simp only [lieLeNorm, hWrap ω ω' e]).1
  have up := opTgt h.powLamLe hq hS.eqv hS.up u₁ lamSm ((mesSmLe fun ω hNeA hw => hNeA (by
    simp only [mvPPoly2, hAlgEqEval] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.mulLeOne_3 h.lamBound_17.2
  have := distBd18 (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω))
    (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j (mvPPoly2 E Z))
  linarith [dist_triangle (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j (mvPPoly2 E Z)))
    (APF.RMA.box (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω)) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j (mvPPoly2 E Z)))
    (APF.RMA.box (yo X) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j (mvPPoly2 E Z)))]
include hj
/-- 给出 dist (yo (mvPPoly2 X₁ V)) (yo X₁) 的上界。 -/
theorem Arithmetic.Reg.distLeAdd_7 {m : ℝ} (hmqAux : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (mvPPoly2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have hValEqStep : DetBy (fun ω => V ω / p) V := by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  obtain ⟨X, E, -, sub14, -, hBddDeg2, d₁, d₀⟩ := Arithmetic.Reg.zModLeDist_2 h hq hS hP mulEqCard hX hi hValEqStep small hmqAux
  have statement_eq_proof_type : T.G j (mvPPoly2 E fun ω => V ω / p) = T.G j E := by
    refine T.zMod_24 j hj.le _ _ (indep7 sub14 (indep2 hBddDeg2 (smInj2 _ _)) hValEqStep).1 sub14 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [mvPPoly2] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [statement_eq_proof_type, div] at d₁
  have eqvRefl := T.eqvReflMat j hj.le
  have cancel := (dist3 hBddDeg2 ((eqvRefl.isCentered E sub14).smul (hiN (Arithmetic.Reg.srMem s) s.lam)) (submodMatrix_33 eqvRefl.eqv sub14 (smInjSm _) _)
    ((hS.eqv.evalEqU (indep7 hX hi (smInjSm V)).1).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) ((hS.eqv.evalEqU hX).mono (smInj _ _))).1
  rw [← cancel, boxMidEqL _ (yo (mvPPoly2 X₁ V)), boxMidEqL _ (yo X₁)]
  linarith [dist_triangle_right (APF.RMA.box (yo (mvPPoly2 X₁ V)) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E)) (APF.RMA.box (yo X₁) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E))
    (APF.RMA.box (yo X) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E))]
/-- 以 4 * δ + 1 为上界。 -/ theorem Arithmetic.Reg.distLeAdd_10 (hmqAux : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {E' : MSS → ZMod (p ^ n)}
    (hu : LocU (pairV X₁ E')) : dist (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω))) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E'))
      (APF.RMA.box (yo X₁) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E')) ≤ 4 * δ + 1 := by
  obtain ⟨hX, eAux, hi⟩ := indepIff.1 hu
  have hValEqStep : DetBy (fun ω => -lieLeNorm E' ω) E' := by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  obtain ⟨X, E, eqv51, sub14, iX, hBddDeg2, d₁, d₀⟩ := Arithmetic.Reg.zModLeDist_2 h hq hS hP mulEqCard hX hi hValEqStep
    (m := (p : ℝ) ^ n) (fun ω => by simpa using qBd E' ω) hmqAux
  simp only [mul_neg] at d₁
  set R := hiN (Arithmetic.Reg.srMem s) s.lam
  have eqvRefl := T.eqvReflMat j hj.le
  have hIndepEq_13 : Indep E E' := indep2 hBddDeg2 (smInj2 _ _)
  obtain ⟨uD, frameFrame⟩ := indep7 sub14 hIndepEq_13 hValEqStep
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
    have i₃ := (indep7 sub14 i₂ (zA2 hValEqStep (smInj2 _ _))).2
    constructor
    · rw [boxMidEqL (yo X₂), ← (dist3 i₃ (real41 uD) (sg16 uD) xEqZero fb).2, indepGtEq i₃ (real41 uD) (sg16 uD) xEqZero fb, flat,
        indepGtEq i₂ (real41 sub14) (sg16 sub14) xEqZero fb]
    · rw [boxMidEqL (yo X₂), ← (dist3 i₂ (real41 sub14) (sg16 sub14) xEqZero fb).2]
  have u₁ := (indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hX hi (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))).1
  have i₁ : Indep E (pairV (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω)) E') := indep2 hBddDeg2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have hIndepEqElim : Indep E (pairV X E') := (iX.elimA hIndepEq_13).2
  have e₁ := (distBd18 _ _ (R • T.G j E')).trans d₁
  have e₀ := (distBd18 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move eqv51 hIndepEqElim).1] at e₁
  rw [(move hX hBddDeg2).2, (move eqv51 hIndepEqElim).2] at e₀
  have fb := (sg16 eAux).mono (smInj2 X₁ E')
  rw [← (dist3 hBddDeg2 (real41 sub14) (sg16 sub14) (smMatGt ((hS.eqv.evalEqU u₁).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) fb)
    (smMatGt ((hS.eqv.evalEqU hX).mono (smInj _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end
end
end

section -- P.M49742
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ENNIsDns
variable [Arithmetic.Reg.srA]
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Arithmetic.Reg.PowSqLe s n C₀ p)
include h
omit [NeZero p] [W.IsDense] in
/-- 给出 dist (entF W X) (entF W (pairV E Q)) 的上界。 -/
theorem Arithmetic.Reg.zModE30 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : MSS → ZMod q} {E : MSS → ZMod m}
    {Q : MSS → Fin (q / m)} (hX : Loc X) (hu : Loc (pairV E Q))
    (hpr : eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) : dist (entF W X) (entF W (pairV E Q)) ≤ 2 * zilberHeights s := by
  have back : DetBy (pairV E Q) fun ω => lieLeNorm E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have card2 : E ω = E ω' := by simpa [zMod13] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [lieLeNorm, card2, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext card2 (Fin.ext e)
  have univ6 : DetBy (fun ω => lieLeNorm E ω + m * (Q ω : ℕ)) (pairV E Q) := by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : MSS → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ := fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [leBdEq (zInj X) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]) : DetBy (lieLeNorm X) X), leBdEq back univ6]
  refine distLeMul_14 h.powLamLe (hX.rootConjecture (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) (hu.rootConjecture univ6) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pairV E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m
/-- 选取 E₀ 使 FilterPrimesPrimes s E₀ (lieLeNorm X')。 -/
theorem Arithmetic.Reg.distLeLam_10 {T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (hLamBd4 : ρ ≤ s.lam)
    {X' : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (hmqAux : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : MSS → ZMod (p ^ n)} (eAux_3 : LocU X₀)
    (hSubmodDistinct_5 : eventProb (fun ω => X₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod (V := sm2 (p ^ n) V) hi.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eA2
  obtain ⟨E₀, eqvAux_53, hSubmod_22, hSubmodDistinct_4⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iL.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eAux_3
  replace idealA5 := idealA5.trans hSmNe3
  replace hSubmodDistinct_4 := hSubmodDistinct_4.trans hSubmodDistinct_5
  refine ⟨E₀, ⟨eqvAux_53, hSubmodDistinct_4.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 hX iL.symm (smInj2 _ _)
  obtain ⟨E'', Q, hESubtypeRange_2, hESubtypeRange, split⟩ := APF.ResGeo.fEqCoeff hle hValEqValIff subtypeRange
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
  have natStarEqGt := Arithmetic.Reg.zModE30 (W := W) h hq hValEqValIff.1 hESubtypeRange_2.1 (split.trans (by linarith))
  have instLogDetMax := opTgt h.powLamLe h.logBd27 (T.eqvReflMat (j + 1) hj).eqv (oneSmulGe (T.diffHj (j + 1) hj)) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V))) with hu
  set u' := (APF.RMA.box (ρ • T.q j (fun ω => E'' ω - L ω)) (s.lamE • entF W (pairV E'' Q))) with hu'
  have e₁ : stabProj (pairV L V) u = stabProj V u := resEq hSubmod_22 (smInj2 _ _)
    (smMatGt (submodMatrix_33 eqvRefl.eqv eqvAux_53 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm hValEqValIff (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) _))
  have e₂ : stabProj (pairV L V) u' = stabProj L u' := resEq hESubtypeRange (smInj _ _)
    (smMatGt (submodMatrix_33 eqvRefl.eqv uD (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm hESubtypeRange_2 (smInj _ _) _))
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
end
end
end

section -- P.M95535
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA ENNIsDns
/-- 借助整数运算证明 ex n j = ex n (j + 1) + 1 + 1。 -/ private theorem regularAddEq_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
/-- 借助整数运算证明 ex n j = (ex n j - 1) + 1。 -/ private theorem regularValPos29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
/-- 借助整数运算证明 ex n j + 1 ≤ 2 * n + 51。 -/ private theorem regularSumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
/-- 给出 s.algMap n C₀ 的上界。 -/ private theorem regularAddBound_181 (s : Sc) (n C₀ k : ℕ) : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
/-- 清除分母后证明左端表达式等于 (Arithmetic.Reg.erA s) a * s.lam。 -/ private theorem regularLamEq_22 {s : Sc} {n C₀ p : ℕ} (h : Arithmetic.Reg.PowSqLe s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / (Arithmetic.Reg.stabRenaming s) (2 * a)) = (Arithmetic.Reg.erA s) a * s.lam := by
  have ht : 0 < (Arithmetic.Reg.sumEv s) := by linarith [h.hLe_6]
  have := h.lamStrictBd
  rw [(h.matrixZModEqPow _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Arithmetic.Reg.erA; positivity), Arithmetic.Reg.erA, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
/-- 逐步推得模整数环的比较关系。 -/ theorem Arithmetic.Reg.arithmeticSubIff_13
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s))
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F), sm7 T j δ yo →
    PderivGt T s j δ (s.logLeRk2 n C₀ (ex n j)) yo → SubmodZModIndepLamData T j (10 * δ + 1) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [Arithmetic.Reg.subIff12 n h₀, Arithmetic.Reg.arSubIff n (by omega : 1 ≤ C₀)] with s num mulEqCard p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.logBound_75 (regularSumLeCard n j)
  have subMemQ := fun (Y : MSS → ZMod (s.logLeRk2 n C₀ (ex n j))) hY =>
    (mulEqCard _ Y (by rw [regularValPos29 n j]; exact regularAddBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub14, -⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) sub14.1
    exact dist_nonneg.trans (hS.up E' E (finLI eAux sub14 hElim_2))
  refine ⟨fun X V hX hi hV => (Arithmetic.Reg.distLeAdd_7 h hj hq hS hP subMemQ ?_ hX hi hV).trans (by linarith),
    fun X E hu => (Arithmetic.Reg.distLeAdd_10 h hj hq hS hP subMemQ ?_ hu).trans (by linarith)⟩
  · exact h.addBd22 (by exact_mod_cast NeZero.pos _) (by rw [regularAddEq_187 hj]; exact h.ratio _)
  · rw [regularValPos29 n j]
    exact_mod_cast h.powBoundAux_144 _
/-- 利用单调性证明与半径有关的存在性结论。 -/ theorem Arithmetic.Reg.existsSubIffIsDense (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : 6 * a' + 9 ≤ Arithmetic.Reg.srA.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)) (j : ℕ), j < n → ∀ (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))),
    sm7 T j ((Arithmetic.Reg.erA s) a * s.lam) yo → SubmodZModIndepLamData T j ((Arithmetic.Reg.erA s) a * s.lam) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo →
    LocU (pairV X X') → let v := stabProj X' (APF.RMA.box ((Arithmetic.Reg.stabRenaming s) r • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))
    radius (polyIff v) ≤ (Arithmetic.Reg.erA s) a * s.lam →
    ∃ yh, SubmodSubmodCondCond T j ((Arithmetic.Reg.erA s) a' * s.lam) yh ∧ ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist v (yh E) ≤ (Arithmetic.Reg.erA s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [Arithmetic.Reg.subIff12 n h₀, Arithmetic.Reg.arSubIff n (by omega : 1 ≤ C₀),
    Arithmetic.Reg.oneLeLam_2 (r + (2 * r + 1) + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.powBdA19 10 r (a' + 1) (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.powBdA19 30 (2 * r + 1) r (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.powBdA19 5 0 a' (Arithmetic.Reg.xLeSr (by norm_num))]
    with s num mulEqCard one ⟨pos, anti, _⟩ lin distBd4 last p W _ T j hj yo X X' hS hP hu v hvAux
  clear hAddLeArith_2
  have h := num p
  have hl := h.lamStrictBd
  have ht : 0 < (Arithmetic.Reg.sumEv s) := by linarith [h.hLe_6]
  obtain ⟨E₀, eqvAux_53, hSubmodDistinct_4⟩ := (mulEqCard _ X' (regularAddBound_181 s n C₀ _) (indepIff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow r
  have e₁ : 10 * ((Arithmetic.Reg.stabRenaming s) r * ((Arithmetic.Reg.erA s) (r + (2 * r + 1) + 1) * s.lam)) ≤ (Arithmetic.Reg.erA s) (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * (Arithmetic.Reg.sumEv s) ^ r * (Arithmetic.Reg.erA s) (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * (Arithmetic.Reg.sumEv s) ^ r * (Arithmetic.Reg.erA s) (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * (Arithmetic.Reg.stabRenaming s) r * s.lam * (Arithmetic.Reg.sumEv s)) * (5 * ((Arithmetic.Reg.stabRenaming s) r * ((Arithmetic.Reg.erA s) (r + (2 * r + 1) + 1) * s.lam)))) ≤
      (Arithmetic.Reg.erA s) (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * (Arithmetic.Reg.sumEv s) ^ (2 * r + 1) * (Arithmetic.Reg.erA s) (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ (Arithmetic.Reg.erA s) r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Arithmetic.Reg.erA, Arithmetic.Reg.erA]; ring
  obtain ⟨yh, hM, hd⟩ := Arithmetic.Reg.distLeMul_74 h hj (h.logBound_75 (regularSumLeCard n j)) (h.powBoundAux_144 _) (h.powLeAdd_5 _) ρ₁ one e₁ e₂
    (regularLamEq_22 h (a' + 1)).le hS hP hu eqvAux_53 hSubmodDistinct_4 hvAux
  have fin : 5 * ((Arithmetic.Reg.erA s) (a' + 1) * s.lam) ≤ (Arithmetic.Reg.erA s) a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
/-- 选取 r 使 r = 2 * a' + 2。 -/ theorem Arithmetic.Reg.distLeLam_4 (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.Reg.srA.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)) (j : ℕ), j < n → ∀ (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))) (V : MSS → ℤ),
    LocU X' → Indep X' V → MatPosBits s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box ((Arithmetic.Reg.stabRenaming s) r • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ (Arithmetic.Reg.erA s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.subIff12 n h₀, Arithmetic.Reg.arSubIff n (by omega : 1 ≤ C₀),
    Arithmetic.Reg.oneLeLam_2 (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.powBdA19 4 0 a' (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 1 (2 * (a' + 1)) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s num mulEqCard one last hρ p W _ T j hj X' V hX hi hV hm
  clear hAddLeArith_2
  have h := num p
  obtain ⟨X₀, eAux_3, hSubmodDistinct_5⟩ := (mulEqCard _ X' (regularAddBound_181 s n C₀ _) hX).2 p
  obtain ⟨L₀, eA2, hSmNe3⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundAux_87] : ((p.1 : ℕ) : ℝ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1))
  have hmqAux : (s.logLeRk2 n C₀ (ex n (j + 1)) : ℝ) / s.logLeRk2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.powBd9]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.logLeRk2 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, dist12, hd⟩ := Arithmetic.Reg.distLeLam_10 h (T := T) hj (h.hLogBd14 _ (regularSumLeCard n (j + 1))) (h.powBoundAux_144 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmqAux eAux_3 hSubmodDistinct_5 eA2 hSmNe3
  refine ⟨E₀, dist12, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lamStrictBd.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [regularLamEq_22 h]
  linarith
end
end
end

section -- P.M71891
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 C' 使 C' = 219。 -/ theorem Arithmetic.Reg.adjoinEq_2 (C₁ : ℝ) (κ : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C₁ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : κ + 6 ≤ Arithmetic.Reg.srA.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * (Arithmetic.Reg.sumEv s) ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / k)) z (ε₁ + ε₂ + 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / k + (Arithmetic.Reg.erA s) (κ + 5))
      (D₁ + D₂ + (Arithmetic.Reg.val5 s) * Real.log (expSubIff z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hAr2, hSLeUniv⟩ := Arithmetic.Reg.polynomialEqIdeal (n := n) hA h₀ C₁ κ (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨c₂, hArBd, hrem⟩ := Arithmetic.Reg.lamBd28 (n := n) hA h₀ 4 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hSLeUniv, hrem, Arithmetic.Reg.addNeLog n (C₀ := C₀) (by omega), Arithmetic.Reg.smBd5 n h₀ 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.arSubIff7 n (C₀ := C₀) (by omega), Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.Reg.mulLeLam_3 (n := n) hn κ (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.arithmeticSubIff_5, Arithmetic.Reg.arSubIff2,
    Arithmetic.Reg.lamNonneg, Arithmetic.Reg.mulBd7 16 (κ + 5) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.antitoneBd, Arithmetic.Reg.evalE9 2 κ (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 2 c₁ (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd (2 * C₁) 1 (Arithmetic.Reg.mulLeSr2 C₁) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.evalEqDep 8 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.valPos13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, erA, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlAux, hLamEqDivEqMulInv⟩ ht hnPAux 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBd73 hPowBd75
  clear hAddLeArith_2 hAr2 hArBd
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 8 ≤ s.J := ht.trans (htlAux.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, diffExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have nonnegativeStarIdentity := sm83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := sm83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (exMvIdeal k v) (by
    simpa [exMvIdeal] using (Nat.cast_le.2 v.2.le).trans (zeroLeCardDistinct.trans hκ))
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valE2 opTgt hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValMvPH j (α - 1 / k)) ((𝒮 p).T.ValMvPH j (1 / k)) _ _
    (expSubIff z) (E' p) (icc5 _ hj m₁) (icc5 _ hj m₂) (loLe _ hj m₁) (loLe _ hj m₂) nonnegativeStarIdentity.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegativeStarIdentity
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, logHeightLeNum, hred⟩ := hSLeUniv 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ ⟨_, _, nonnegativeStarIdentity.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    valE2, fun p v => loc15 (by linarith) (valE2 p) (opTgt p) (hg v)⟩ hj hk zeroLeCardDistinct hQ (by linarith) hα hα' hε hPowBd73 hPowBd75
  have hw₁ : 0 ≤ 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / k := by have := hw.pos; positivity
  refine Arithmetic.Reg.ar23 (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : (Arithmetic.Reg.val5 s) * Real.log (expSubIff z) ≤ s.lam * (C₁ * s.J) := mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : (Arithmetic.Reg.sumEv s)⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : (Arithmetic.Reg.erA s) (κ + 5) ≤ (Arithmetic.Reg.sumEv s)⁻¹ := by simpa [Arithmetic.Reg.erA] using erA (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg          (powNonneg l₁ hnPAux) (powNonneg l₂ hnPAux))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hMulMemAdjoin.trans inv, by linarith]
    linarith
end
end
end

section -- P.M99386
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.Reg.srA]
open RMA
/-- 给出 C₁ * s.J 的上界。 -/ theorem Arithmetic.Reg.mulLePow_17 (C₁ : ℝ)
    [Arithmetic.Reg.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * (Arithmetic.Reg.sumEv s)⌋₊ := by
  filter_upwards [Arithmetic.Reg.logLeAr, Arithmetic.Reg.cBd C₁ (Arithmetic.Reg.xLeSr2 C₁), Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hLog9 hC hJA ht
  have hN : 4 * (Arithmetic.Reg.sumEv s) ≤ ⌊5 * (Arithmetic.Reg.sumEv s)⌋₊ := by linarith [Nat.lt_floor_add_one (5 * (Arithmetic.Reg.sumEv s))]
  have mulReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ ≤ Real.exp ((Arithmetic.Reg.sumEv s) + (Arithmetic.Reg.sumEv s)) := by
        have e := (Real.log_le_iff_le_exp (by linarith)).1 hLog9
        rw [Real.exp_add]
        exact mul_le_mul e e (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (⌊5 * (Arithmetic.Reg.sumEv s)⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
/-- 逐步推得 5 ≤ ⌈(Arithmetic.Reg.sumEv s) ^ κ⌉₊ 等条件。 -/
theorem Arithmetic.Reg.powBoundAux_99 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, 5 ≤ ⌈(Arithmetic.Reg.sumEv s) ^ κ⌉₊ ∧ (Arithmetic.Reg.sumEv s) ^ κ ≤ ⌈(Arithmetic.Reg.sumEv s) ^ κ⌉₊ ∧
    (⌈(Arithmetic.Reg.sumEv s) ^ κ⌉₊ : ℝ) ≤ 2 * (Arithmetic.Reg.sumEv s) ^ κ := by
  filter_upwards [Arithmetic.Reg.evalEqDep 5 (Arithmetic.Reg.xLeSr (by norm_num))] with s ht
  have h : 5 ≤ (Arithmetic.Reg.sumEv s) ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ (Arithmetic.Reg.sumEv s) ^ κ by linarith)]⟩
/-- 用平方根定义 oneA。 -/ def Arithmetic.Reg.oneA (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  (Arithmetic.Reg.erA s) (κ + 5) + r * ((Arithmetic.Reg.erA s) (κ + 6) + 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / k + (Arithmetic.Reg.erA s) (κ + 5))
/-- 清除分母后证明平方根的比较关系。 -/ theorem Arithmetic.Reg.addLeMul {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ k r : ℝ, 0 < k → k ≤ 2 * (Arithmetic.Reg.sumEv s) ^ κ →
    r ≤ 5 * (Arithmetic.Reg.sumEv s) → k * (Arithmetic.Reg.oneA s κ k r + (Arithmetic.Reg.erA s) (κ + 6)) ≤ √(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s)) := by
  filter_upwards [Arithmetic.Reg.arithmeticSubIff_5, Arithmetic.Reg.evalEqDep ((928 * √n) ^ 2) (Arithmetic.Reg.powLeSubring n),
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.antitoneBd]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk zeroLeCardDistinct hr
  have ht₀ : 0 < (Arithmetic.Reg.sumEv s) := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : (Arithmetic.Reg.sumEv s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * (Arithmetic.Reg.erA s) (κ + 5) ≤ 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 :=
    calc k * (Arithmetic.Reg.erA s) (κ + 5) ≤ 2 * (Arithmetic.Reg.sumEv s) ^ κ * (Arithmetic.Reg.erA s) (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * ((Arithmetic.Reg.sumEv s) * (Arithmetic.Reg.sumEv s)⁻¹) ^ κ * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 := by rw [Arithmetic.Reg.erA]; ring
      _ = 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * (Arithmetic.Reg.erA s) (κ + 6) ≤ 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * (Arithmetic.Reg.erA s) (κ + 6) + 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 2 * √(winMass (Arithmetic.Reg.srMem s)) + k * (Arithmetic.Reg.erA s) (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : (Arithmetic.Reg.sumEv s)⁻¹ ^ 4 ≤ (Arithmetic.Reg.sumEv s)⁻¹ * (2 * √(winMass (Arithmetic.Reg.srMem s))) :=
    calc (Arithmetic.Reg.sumEv s)⁻¹ ^ 4 ≤ (Arithmetic.Reg.sumEv s)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 ≤ (Arithmetic.Reg.sumEv s)⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc k * (Arithmetic.Reg.oneA s κ k r + (Arithmetic.Reg.erA s) (κ + 6)) = k * (Arithmetic.Reg.erA s) (κ + 5) + k * (Arithmetic.Reg.erA s) (κ + 6) +
        r * (k * (Arithmetic.Reg.erA s) (κ + 6) + 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 2 * √(winMass (Arithmetic.Reg.srMem s)) + k * (Arithmetic.Reg.erA s) (κ + 5)) := by
        rw [Arithmetic.Reg.oneA, show (Arithmetic.Reg.srMem s) = (Arithmetic.Reg.sumEv s)⁻¹ ^ 2 from rfl]
        generalize (Arithmetic.Reg.sumEv s)⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 + 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 + 5 * (Arithmetic.Reg.sumEv s) * (2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 + 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 2 * √(winMass (Arithmetic.Reg.srMem s)) + 2 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5) := by
        gcongr
    _ = 4 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 5 + 20 * (Arithmetic.Reg.sumEv s)⁻¹ ^ 4 + 10 * ((Arithmetic.Reg.sumEv s)⁻¹ * √(winMass (Arithmetic.Reg.srMem s))) := by field_simp; ring
    _ ≤ 58 * ((Arithmetic.Reg.sumEv s)⁻¹ * √(winMass (Arithmetic.Reg.srMem s))) := by linarith
    _ = √(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s)) * (928 * √n / √(Arithmetic.Reg.sumEv s)) := by
        rw [div_mul_div_comm, mul_assoc _ √(Arithmetic.Reg.sumEv s), Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
/-- 清除分母后证明 r * (1 / k) ≤ 1 / 2 等条件。 -/
theorem Arithmetic.Reg.rLeAdd (a : ℕ) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ k r : ℝ, (Arithmetic.Reg.sumEv s) ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * (Arithmetic.Reg.sumEv s) →
    r * (1 / k) ≤ 1 / 2 ∧ Arithmetic.Reg.oneA s (a + 3) k r + r * (1 / k) * √(winMass (Arithmetic.Reg.srMem s)) ≤ (Arithmetic.Reg.erA s) a := by
  filter_upwards [Arithmetic.Reg.arithmeticSubIff_5, Arithmetic.Reg.evalEqDep 4 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.powBdA19 26 0 (a + 2) (Arithmetic.Reg.xLeSr (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ memComplSingletonIff_7 k r hk hr₀ hr
  have ht₀ : 0 < (Arithmetic.Reg.sumEv s) := by linarith
  have hu : (Arithmetic.Reg.sumEv s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ (Arithmetic.Reg.erA s) (a + 3) := by rw [Arithmetic.Reg.erA, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hvAux := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * (Arithmetic.Reg.sumEv s) * (Arithmetic.Reg.erA s) 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / (Arithmetic.Reg.sumEv s) ^ 2 := by rw [Arithmetic.Reg.erA]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → (Arithmetic.Reg.erA s) b ≤ (Arithmetic.Reg.sumEv s)⁻¹ * (Arithmetic.Reg.erA s) (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : (Arithmetic.Reg.srMem s) ≤ 1 := pow_le_one₀ (show 0 ≤ (Arithmetic.Reg.sumEv s)⁻¹ by positivity) hu
    have h₁ : 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / k ≤ 2 * 1 * (Arithmetic.Reg.sumEv s)⁻¹ * (Arithmetic.Reg.erA s) (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at memComplSingletonIff_7
    calc Arithmetic.Reg.oneA s (a + 3) k r + r * (1 / k) * √(winMass (Arithmetic.Reg.srMem s)) ≤ (Arithmetic.Reg.erA s) (a + 3) + 5 * (Arithmetic.Reg.sumEv s) * ((Arithmetic.Reg.sumEv s)⁻¹ * (Arithmetic.Reg.erA s) (a + 3) +
          2 * 1 * (Arithmetic.Reg.sumEv s)⁻¹ * (Arithmetic.Reg.erA s) (a + 3) + (Arithmetic.Reg.sumEv s)⁻¹ * (Arithmetic.Reg.erA s) (a + 3)) + 5 * (Arithmetic.Reg.sumEv s) * (Arithmetic.Reg.erA s) (a + 3) * (Arithmetic.Reg.sumEv s)⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold Arithmetic.Reg.oneA
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * (Arithmetic.Reg.erA s) (a + 3) := by field_simp; ring
      _ ≤ (Arithmetic.Reg.erA s) a := memComplSingletonIff_7.trans (anti (by omega))
/-- 选取 M 使 M = c + c' + 4。 -/ theorem Arithmetic.Reg.rLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C₁ : ℝ)] (hAddLeAr : c + c' + 6 ≤ Arithmetic.Reg.srA.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2,
    s.lam ^ c + s.lam ^ c' + (Arithmetic.Reg.val5 s) * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * (Arithmetic.Reg.sumEv s) →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ (Arithmetic.Reg.val5 s) * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.lamNonneg, Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.Reg.evalE9 (n * ((n + 4) * C₀ + 22)) 1 (Arithmetic.Reg.addLeSr3 n C₀) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.evalE9 6 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd (4 * n * C₁) 1 (Arithmetic.Reg.mulLeSubring_4 n C₁) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 1 (c + c' + 1 + 2 + 1 + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.cBd 4 (Arithmetic.Reg.xLeSr (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨weierstrassCurve_32, hΔ, _⟩ hn h6Aux hC hM ⟨ht, htlAux, _⟩ hJA
  clear hAddLeAr
  have hl : 2 ≤ s.lam := ht.trans htlAux
  rw [pow_one] at hn h6Aux hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSubIff n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : (Arithmetic.Reg.val5 s) * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam * s.lam := mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [powBd35 hl c c', powBd35 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : (Arithmetic.Reg.val5 s) * j * z ≤ s.lam * n * (C₁ * s.J) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end
end
end

section -- P.M88380
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 C' 使 C' = 219。 -/ theorem Arithmetic.Reg.subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C₁ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : κ + 6 ≤ Arithmetic.Reg.srA.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    (Arithmetic.Reg.kkA s) κ * (ε₁ + ε₂) ≤ √(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / (Arithmetic.Reg.kkA s) κ)) z
      (ε₁ + ε₂ + 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / (Arithmetic.Reg.kkA s) κ + (Arithmetic.Reg.erA s) (κ + 5))
      (D₁ + D₂ + (Arithmetic.Reg.val5 s) * Real.log (expSubIff z) + s.lam ^ C')) := by
  obtain ⟨C', hAr2, h⟩ := Arithmetic.Reg.adjoinEq_2 (n := n) hA h₀ C₁ κ (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h, Arithmetic.Reg.powBoundAux_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j ((Arithmetic.Reg.kkA s) κ) hj h₁ h₂
omit hA in
/-- 逐步推得乘方的比较关系。 -/ theorem Arithmetic.Reg.zLeLam {j a c : ℕ} (hj : j ≤ n) (h : Arithmetic.Reg.SubIffFamCond_3 d n C₀ j (a + 1) c) (hA : NumMap d C)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : a + 2 ≤ Arithmetic.Reg.srA.al) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2,
    ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic.Reg.erA s) a) (s.lam ^ c) := by
  filter_upwards [h, Arithmetic.Reg.inj2 (n := n) hA h₀, Arithmetic.Reg.arSubIff7 n (C₀ := C₀) (by omega), Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.Reg.powBdA19 2 0 a (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.mulBd7 1 (a + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num))]
    with s h htrAux mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJA 𝒮 z hz hz'
  clear hAddLeArith_2
  have hL := sm83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJA])) (one_le_pow₀ hJA)) hbase
  have size : Real.exp z ≤ s.logLeRk2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algMap n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algMap n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (smLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrAux 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflMat j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
/-- 选取 a 使 a = a' + 9。 -/ theorem Arithmetic.Reg.fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C₁ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : a' + 10 ≤ Arithmetic.Reg.srA.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    Arithmetic.Reg.SubIffFamCond_3 d n C₀ (j + 1) a c → Arithmetic.Reg.SubIffFam4 d n C₀ C₁ j a c → Arithmetic.Reg.SubIffFam4 d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨c', hAr2, xRepAux_3⟩ := Arithmetic.Reg.subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨M, hArBd, hM⟩ := Arithmetic.Reg.rLeLam n h₀ C₁ c c' (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun hT0Aux hT => ?_⟩
  filter_upwards [xRepAux_3, hM, hT, Arithmetic.Reg.zLeLam (n := n) h₀ hj hT0Aux hA (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.mulLePow_17 C₁,
    Arithmetic.Reg.powBoundAux_99 (κ := a' + 3) (by omega), Arithmetic.Reg.addLeMul (n := n) (Nat.zero_lt_of_lt hj) (a' + 3), Arithmetic.Reg.rLeAdd a',
    Arithmetic.Reg.lamNonneg, Arithmetic.Reg.arSubIff2, Arithmetic.Reg.antitoneBd, Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega), Arithmetic.Reg.lamBd2]
    with s xRepAux_3 ⟨hB, hM⟩ hT hbase primeCond_24 ⟨_, hk, hk'⟩ hstepA hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlAux, _⟩ 𝒮 z hz hzJ
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  change 0 ≤ (Arithmetic.Reg.val5 s) at σ
  change (Arithmetic.Reg.sumEv s) ^ (a' + 3) ≤ (Arithmetic.Reg.kkA s) (a' + 3) at hk
  change ((Arithmetic.Reg.kkA s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((Arithmetic.Reg.kkA s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (Arithmetic.Reg.sumEv s)⌋₊, (r : ℝ) ≤ 5 * (Arithmetic.Reg.sumEv s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowA : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (Arithmetic.Reg.val5 s) * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (Arithmetic.Reg.erA s) (a' + 3 + 6) + 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / k + (Arithmetic.Reg.erA s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z (Arithmetic.Reg.oneA s (a' + 3) k r)
    ((Arithmetic.Reg.val5 s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalEval.add35]
    refine Arithmetic.Reg.ar23 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (Arithmetic.Reg.val5 s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowA c', mul_nonneg r.cast_nonneg (hpowA M)]
  have step : ∀ r < ⌊5 * (Arithmetic.Reg.sumEv s)⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalEval.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBd75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine Arithmetic.Reg.ar23 (xRepAux_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstepA k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowA c'])) (le_of_eq ?_) ?_
    · simp only [Arithmetic.Reg.oneA, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (TranscendentalEval.addBd51 (Δ := s.logSubIff n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := TranscendentalEval.mulBd20 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (primeCond_24.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mulReal, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * (Arithmetic.Reg.sumEv s)⌋₊ * (1 / k) * √(winMass (Arithmetic.Reg.srMem s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcard.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalEval.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
end
end
end

section -- P.M37302
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 a 使 a = 9 * a' + 20。 -/ theorem Arithmetic.Reg.eval8 {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : 7 * a' + 17 ≤ Arithmetic.Reg.srA.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = c + 192 ∧ (Arithmetic.Reg.KeepKeep d n C₀ j a c → Arithmetic.Reg.SubIffFamCond_2 d n C₀ j a' C')) := by
  obtain ⟨r, a₁, hAr2, hArBd, hloc⟩ := Arithmetic.Reg.existsSubIffIsDense n h₀ (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArMvP, range117⟩ := Arithmetic.Reg.isRatGtDist_2 (n := n) hA h₀ r 3 c (by omega) (Arithmetic.Reg.mvP3 (by intro _ _; omega)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6, h, hloc, range117, Arithmetic.Reg.isRelBind (n := n) hA h₀ 4 (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.arithmeticSubIff_13 n h₀, Arithmetic.Reg.arithmeticBound_2 n h₀,
    Arithmetic.Reg.lamBd 1 C' (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.mulBd7 3 (a' + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s hs h hloc range117 hcop hper small hJA one tiA 𝒮
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) ne
  have hXY := B.valE2 (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _)
  obtain ⟨hX, hY, ind⟩ := indepIff.1 hXY
  have hW : LocU (mvPPoly2 B.X (lieLeNorm B.Y)) := indepEquiv hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (sumLeCard n j)) hy
  have isRelBind := hcop 𝒮 w _ _ (fun p => stabProj B.Y (APF.RMA.box ((Arithmetic.Reg.stabRenaming s) r • yo p B.X) (s.lamE • entF (𝒮 p).W (mvPPoly2 B.X (lieLeNorm B.Y))))) hw le_rfl
    (by linarith [hs.powBoundAux_72])
  refine ⟨B.natural2, w, hw, ((shadow.depGt hSmall_7).depGt isRelBind).mono ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.valPos4 (a' + 1), hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, mapsToE, opTgt⟩, hp₁⟩, hp₂⟩
  have weight : (Arithmetic.Reg.sumEv s) ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p B.X)) ≤ (Arithmetic.Reg.erA s) (a₁ + a' + 2) * s.lam := by
    rw [← hs.pow20 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left opTgt (pow_pos hs.valPos5 r).le
  have hMulLeMulOfNonnegRightEq_21 := mul_le_mul_of_nonneg_right (hs.powLeLeOneInvPosLe (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh mapsToE).mono (by linarith)) hXY (by linarith [hs.oneBd14 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + (Arithmetic.Reg.erA s) (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [DenseD.dist8]
  exact hyh E hE
/-- 选取 a 使 a = 5 * a' + 16。 -/ theorem Arithmetic.Reg.castEqV {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : 5 * a' + 17 ≤ Arithmetic.Reg.srA.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = c + 380 ∧ (Arithmetic.Reg.SubIffFamCond_2 d n C₀ j a c → Arithmetic.Reg.SubIffFamCond_3 d n C₀ j a c → Arithmetic.Reg.SubIffFam d n C₀ j a' C')) := by
  obtain ⟨a₁, hAr2, hloc⟩ := Arithmetic.Reg.polynomialIffLeLam n h₀ (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArBd, prodMulDistribHprod⟩ := Arithmetic.Reg.isRatBd hA h₀ 4 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArMvP, hQ⟩ := Arithmetic.Reg.submodMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (Arithmetic.Reg.mvP3 (by intro _ _; omega)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6, h, h', hloc, prodMulDistribHprod, hQ, Arithmetic.Reg.arithmeticBound_2 n h₀, Arithmetic.Reg.coordBd n h₀,
    Arithmetic.Reg.arithmeticSubIff_4 n h₀, Arithmetic.Reg.oneBd31 n (C₀ := C₀) (by omega),
    Arithmetic.Reg.lamBd 1 (c + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.mulBd7 1 (a' + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))]
    with s hs h h' hloc prodMulDistribHprod hQ small mulEqCard hat base hJA one tiA 𝒮
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP
  set δ := (Arithmetic.Reg.erA s) (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  have hq := s.leLeftLamLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ 1) (coordIdx (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd hq (s.leLeftLamLe n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (lieLeNorm B.Y) (mulEqCard 1 B.natural2 le_rfl)
    fun ω => (qBd _ ω).trans (by exact_mod_cast prodLeDeg base (oneBound_19 n j))
  have hPowLeG_3 := hG.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  have range : 4 * (s.lam * ((Arithmetic.Reg.sumEv s) + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * ((Arithmetic.Reg.sumEv s) + 1) ≤ s.lam * (Arithmetic.Reg.sumEv s) ^ 2 := by gcongr; linarith [hs.mulLePow10, hs.t]
    linarith [hs.lamBd10, hs.derivle (show 2 ≤ 4 by omega), hs.oneLeLam 2]
  have hc := hs.derivle (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, hRedEqVerts⟩ := prodMulDistribHprod y _ _ _ _ _ hy hPowLeG_3 le_rfl (by linarith [hs.oneLeLam 4])
    (by linarith [hs.powBd52]) (by linarith [hs.powBd52])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.lamBd7 (show c + 1 < c + C₁ + 2 by omega), hs.lamBd7 (show C₁ < c + C₁ + 2 by omega), hs.oneLeLam (c + C₁ + 2)]
  have hValueNonposSubmodMatrix : ∀ p, ∃ valueNonpos : (𝒮 p).W.M.F, StabFix (pairV B.X B.Y) valueNonpos ∧ (SubmodSubmodCondCond (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) →
        dist valueNonpos (APF.RMA.box (yh p E₁) (s.lamE • (𝒮 p).T.G j E₂)) ≤ 4 * δ + 1) ∧
      (δ ≤ (Arithmetic.Reg.erA s) a₁ * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B valueNonpos)) ≤ (Arithmetic.Reg.erA s) a₁ * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B valueNonpos))) ≤ (Arithmetic.Reg.erA s) a₁ * s.lam → ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) →
        dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B valueNonpos)) ((𝒮 p).T.q j E) ≤ (Arithmetic.Reg.erA s) (a' + 1) * s.lam)) := fun p => by
    by_cases mid : SubmodSubmodCondCond (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, submodMatrix_12 _, fun h => absurd h mid⟩
  choose valueNonpos fix hzo using hValueNonposSubmodMatrix
  obtain ⟨w, hw, -, -, hSmall_7⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.lamBd7 (show 4 < 5 by omega), hs.oneLeLam 4]) fix
  refine ⟨B.natural3, w, hw, EvalGtNcard.mono (((shadow.depGt lift).depGt hRedEqVerts).depGt hSmall_7) ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1), hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, opTgt⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := hzo p mid
  obtain ⟨E₁, hCoeffMemBd⟩ := hat _ B.natural3 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, monic35⟩ := hat 1 B.natural2 le_rfl p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ hCoeffMemBd monic35
    rw [← (𝒮 p).dist8, DenseD.coneMatEq, DenseD.isoEqEq, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G)) ((𝒮 p).evalEqZero2 (yh p E₁))
      (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂))
    rw [AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ monic35) hl.le
    linarith [opTgt E₁ hCoeffMemBd, hs.oneBd14 4, dist_triangle4 (A.reduceFil p.1 z) (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G)))
      (APF.RMA.box ((𝒮 p).evalEqZero2 (yh p E₁)) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂))) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.locA (locAux_13 (coord3 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.hLt2 j hj).eqv _ _ hE.1, ← (𝒮 p).dist8, DenseD.appTopEq] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
/-- 选取 a 使 a = 3 * a' + 5。 -/ theorem Arithmetic.Reg.maxIdealId2 {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : 2 * a' + 5 ≤ Arithmetic.Reg.srA.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = c + 258 ∧ (Arithmetic.Reg.SubIffFam d n C₀ j a c → Arithmetic.Reg.SubIffFamCond_3 d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, hAr2, hloc⟩ := Arithmetic.Reg.distLeLam_4 n h₀ (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArBd, range117⟩ := Arithmetic.Reg.isRatGtDist_2 (n := n) hA h₀ r 5 c (by omega) (Arithmetic.Reg.mvP3 (by intro _ _; omega)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6, h, hloc, range117, Arithmetic.Reg.arSubIff3 (n := n) hA h₀ 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.arithmeticBound_2 n h₀, Arithmetic.Reg.oneBd15 n, Arithmetic.Reg.oneLeLam_2 (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.mulBd7 2 (a' + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s hs h hloc range117 hSupE small hG one tiA 𝒮 V mulEqCard hV
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.lamStrictBd
  have hq := s.leLeftLamLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := mulEqCard.1
  obtain ⟨g, l', indepFunGt, move⟩ := locEqCoord (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.hLt2 j hj).eqv) (locAux_13 (coord3 hq l).1) g
  rw [show moveVar g (lieLeNorm (coordVar _ l)) = lieLeNorm (coordVar _ l') from congrArg lieLeNorm move] at lift'
  have hX := coord3 hq l'
  have ind := indepA (dependsCoord _ l') hI (Finset.disjoint_singleton_left.2 indepFunGt)
  choose E₀ dist12 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind mulEqCard hV
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) mulEqCard.1 (indepEquiv hX ind) (small _ (sumLeCard n _))
    (hy.g hA g)
  have hGLeLam : s.lamE ≠ 0 := fun e => hl.ne' (by rw [← hs.lamE, e, NNReal.coe_zero])
  have leRfl_3 : Arithmetic.Reg.RedFun 𝒮 (2 * (Arithmetic.Reg.erA s) (a' + 1)) (5 * (Arithmetic.Reg.erA s) (a' + 1)) (s.lamE⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine EvalGtNcard.mono (EvalGtNcard.depGt lift' hSmall_7) (by linarith [hs.powLeLeOneInvPosLe (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : (Arithmetic.Reg.sumEv s) ^ r * dist (A.reduceFil p.1 (g • y)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.q j (E₀ p))) ≤ (Arithmetic.Reg.erA s) (a' + 1) * s.lam := by
      rw [← hs.pow20 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (dist12 p)) (pow_pos hs.valPos5 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist8, DenseD.isoEqEq] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := RMA.distE s.lamE (A.reduceFil p.1 (s.lamE⁻¹ • w)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G (j + 1) E))
    rw [AGG.resE, smul_smul, mul_inv_cancel₀ hGLeLam, one_smul, hs.lamE, ← AGG.resE] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have subfieldEq_2 := hs.mulLeOne2 a'.succ_pos
  obtain ⟨G, hShadow, smExp7⟩ := hSupE 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.eqvReflMat _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith)
    (hw.smul hA s.lamE⁻¹) leRfl_3
  refine ⟨G, hShadow.mono le_rfl ?_, smExp7.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lamE]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.logBd2)
  all_goals linarith [hs.addBd26 a', hs.valPos4 (a' + 1), hs.valPos21 1]
end
end
end

section -- P.M79951
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA MatIsSymmCases
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 给出 dist G (stabProj B.Y G) 的上界。 -/ theorem Arithmetic.Reg.distLeMul_33 (a c : ℕ) (ha : 1 ≤ a)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : a + 1 ≤ Arithmetic.Reg.srA.al) (hAddLeAr : c + 1 ≤ Arithmetic.Reg.srA.be) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), Arithmetic.Reg.InitH d 𝒮 B G ((Arithmetic.Reg.erA s) a) (s.lam ^ c) → dist G (stabProj B.Y G) ≤ 3 * (Arithmetic.Reg.erA s) a := by
  filter_upwards [Arithmetic.Reg.bLeDist hA h₀ 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.arSubIff n (le_trans (by norm_num) h₀),
    Arithmetic.Reg.arSubIff6, Arithmetic.Reg.valPos13 h₀,
    Arithmetic.Reg.mulBd7 1 a (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.evalEqDep 4 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 2 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 1 c (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hd mulEqCard hat hP tiA erA ht hl hJA hJ₁ 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr
  have size : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valE2 : LocU B.Y := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).2.1
  have hSizeEq_7 := mulEqCard _ B.Y size valE2
  refine distBd30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflMat j hj.le).eqv) hSizeEq_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : (Arithmetic.Reg.erA s) a ≤ 1 / 4 := (erA.2.1 ha).trans (by rw [Arithmetic.Reg.erA, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeRk (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeEq_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFil p.1 (g • G)) (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))]
omit hA in
/-- 选取 σ 使 Function.Injective (boxMod2 ℚ ∘ σ)。 -/ private theorem Arithmetic.Reg.injectiveLeErr
    [Arithmetic.Reg.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (r : ℕ) (z : Fin (s.boxSubmodZMod C₀ + 1) → A.M.F)
    (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (∀ i, StepStep (z i) (s.polyMvP 16) (r * s.polyMvP 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxMod2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
        (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ 1 ∧
      EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧ ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [Arithmetic.Reg.mulLeLam_4 h₀, Arithmetic.Reg.cLeLam 11 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.valPos13 h₀,
    Arithmetic.Reg.antitoneBd] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (boxMod2 ℚ : Fin (s.boxSubmodZMod C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have cellA : 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ≤ 5 * s.tiA 12 :=
    calc 5 * r * (s.polyMvP 16 : ℝ) ^ 2 = 5 * (s.polyMvP 16 * (r * s.polyMvP 16)) := by ring
      _ ≤ 5 * (s.polyMvP 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.tiA 12 := by rw [lamEq_5 l₀.le, lamEq_8 l₀ 12 4]
  have elimNeZero := (injectiveDataLePow A.mass pos (cardAux_37 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans cellA
  have low : ∀ σ, -s.lam ^ 8 ≤ radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) +
      injectiveData_2 A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ := fun σ => by
    have : (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (matLeMul _ _)).trans
        (mul_le_mul (((hz i).2.filterLeB A.mass).1.trans hr) (((stepCondInjectiveData A.mass σ _).filterLeB A.mass).1.trans hr)
          (valNN _) (by positivity))
    linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ,
      sq_nonneg (radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0))]
  have mean : ∀ p : sm12 C₀ s.J, (𝔼 σ, (err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ)) ≤ 6 * s.tiA 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hInjectiveEq_25 : (𝔼 σ : Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1), injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) ≤ _ :=
      injectiveLePow_2 (addGt22 (K := AlgClosZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.tiA 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.tiA 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.tiA; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans cellA, hInjectiveEq_25.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := EvalGtNcard.addBound_154 _ (fun σ p => err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (injectiveNonneg σ))) elimNeZero (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (EvalGtNcard.filterH le_rfl mean)
  have t₁ : s.tiA 12 * s.lam ^ 11 = s.tiA 1 := lamEq_8 l₀ 1 11
  have t₂ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.tiA 12 ≤ s.tiA 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.tiA 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.tiA 12 + (5 * s.tiA 12 + s.lam ^ 8) / s.lam ^ 11) / s.tiA 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.tiA 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
      ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [injectiveNonneg (ν := boxMod2 (AlgClosZMod p.1)) σ], injectiveNeZero_2 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.jLeRk (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ]
omit hA in
/-- 构造满足距离条件的 u。 -/ private theorem Arithmetic.Reg.errGtLam (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.Reg.srA.al) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), Arithmetic.Reg.InitH d 𝒮 B G ς D' → Arithmetic.Reg.MvPIsLeft d 𝒮 B y R D ε →
    Arithmetic.Reg.GaloisConjugateShifts d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * (Arithmetic.Reg.sumEv s) * s.lam → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) ∧ EvalGtNcard (ε + ς + s.tiA 16) fun p =>
        StepH (u p) (R + 2 * s.lam * (Arithmetic.Reg.sumEv s)) ∧ sm7 (𝒮 p).T j (ε * s.lam + (Arithmetic.Reg.erA s) a' * s.lam) (locA3 B.X (stabProj B.X (u p))) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN (Arithmetic.Reg.srMem s) s.lam * ς + 3 * s.tiA 16) + 1 := by
  classical
  filter_upwards [Arithmetic.Reg.arithmeticSubIff_12 n h₀ a' (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.evalEqDep 3 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear hAddLeArith_2
  obtain ⟨suppLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : sm12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ suppLeLog →
        StepH u (R + 2 * s.lam * (Arithmetic.Reg.sumEv s)) ∧ sm7 (𝒮 p).T j (ε * s.lam + (Arithmetic.Reg.erA s) a' * s.lam) (locA3 B.X (stabProj B.X u)) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 u) ≤ √(err σ) + (ε * s.lam + hiN (Arithmetic.Reg.srMem s) s.lam * ς + 3 * s.tiA 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ suppLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, opTgt⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ (Arithmetic.Reg.sumEv s) ^ 2 * s.lam := by
      have h₁ := distBd15 ((𝒮 p).evalEqZero2 (yo B.X)) (A.reduceFil p.1 y)
      rw [((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * (Arithmetic.Reg.sumEv s) + ε) * s.lam ≤ (Arithmetic.Reg.sumEv s) ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN (Arithmetic.Reg.srMem s) s.lam * ς + 3 * s.tiA 16) r (A.reduceFil p.1 z₀) sh range size hz.low hr
      ((stepCondRes p.1).2 hz.cellA) fun E hE => by
        have box := distBd (A.reduceFil p.1 y) (hiN (Arithmetic.Reg.srMem s) s.lam • A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 (yo B.X))
          (hiN (Arithmetic.Reg.srMem s) s.lam • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
        rw [RMA.distE] at box
        rw [(𝒮 p).coneMatEq, (𝒮 p).isoEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN (Arithmetic.Reg.srMem s) s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, suppLeLog, card, e₂⟩
/-- 给出 radius y' ^ 2 的上界。 -/ private theorem Arithmetic.Reg.powLeLam_10 (a c : ℕ) (ha : 1 ≤ a)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : a + 1 ≤ Arithmetic.Reg.srA.al) (hAddLeAr : c + 1 ≤ Arithmetic.Reg.srA.be) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), Arithmetic.Reg.InitH d 𝒮 B G ((Arithmetic.Reg.erA s) a) (s.lam ^ c) →
    Arithmetic.Reg.MvPIsLeft d 𝒮 B y R D ε → Arithmetic.Reg.GaloisConjugateShifts d C₀ s y G R D' r z₀ → radius y ≤ 2 * (Arithmetic.Reg.sumEv s) * s.lam → radius u ≤ s.lam ^ 4 →
    u.mom1 = z₀.mom1 → cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) → dist y' (stabProj B.X u.negShift) ≤ s.tiA 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * (Arithmetic.Reg.erA s) a * s.lam ^ 2 := by
  filter_upwards [Arithmetic.Reg.distLeMul_33 (n := n) hA h₀ a c ha (Arithmetic.Reg.mvP3 (by intro _ _; omega)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.evalEqDep 3 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 140 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cLeLam 10 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.oneLeLam_2 a (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.antitoneBd]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos opTgt hΨ
  clear hAddLeArith_2 hAddLeAr
  have l₀ : 0 < s.lam := by linarith
  have ϱ := Arithmetic.Reg.arithmeticLeLam l₀.le (by linarith)
  have t₁ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.tiA 2 * s.lam = s.tiA 1 := by simpa using lamEq_8 l₀ 1 1
  have t₃ : s.tiA 3 * s.lam = s.tiA 2 := by simpa using lamEq_8 l₀ 2 1
  have t₄ : s.tiA 16 ≤ s.tiA 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.tiA 16 * s.lam ^ 4 ≤ s.tiA 1 := (lamEq_8 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAntiEq_2 := anti.2.2.1 16
  have hMulEq_85 : 10 * s.tiA 1 ≤ 1 := by nlinarith
  have cellA : 3 * s.tiA 16 ≤ s.tiA 2 := by nlinarith
  have real41 : radius G ≤ (Arithmetic.Reg.sumEv s) + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN (Arithmetic.Reg.srMem s) s.lam * radius G + 1 ≤ 7 * (Arithmetic.Reg.sumEv s) * s.lam := by
    have := mul_le_mul ϱ real41 (valNN G) (by positivity)
    nlinarith
  have contDiffAtE := logDetEq B (s.leLeftLamLe ..) (s.leLeftLamLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.opTgt.trans cellA) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiA 2 * (7 * (Arithmetic.Reg.sumEv s) * s.lam) ≤ 1 :=
    calc 20 * s.tiA 2 * (7 * (Arithmetic.Reg.sumEv s) * s.lam) = s.tiA 2 * s.lam * (140 * (Arithmetic.Reg.sumEv s) ^ 1) := by ring
      _ ≤ s.tiA 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) ^ 2 * (3 * (Arithmetic.Reg.erA s) a) ^ 2 ≤ 36 * (Arithmetic.Reg.erA s) a * s.lam ^ 2 := have := anti.1 a
    calc _ = (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) ^ 2 * (9 * (Arithmetic.Reg.erA s) a * (Arithmetic.Reg.erA s) a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * (Arithmetic.Reg.erA s) a * 1) := by gcongr; exact anti.2.1 (Nat.zero_le a)
      _ = 36 * (Arithmetic.Reg.erA s) a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ (Arithmetic.Reg.erA s) a * s.lam ^ 2 := by nlinarith
  have close : radius y' ≤ radius (stabProj B.X u) + 3 * s.tiA 16 := by
    have h₁ := (distBound_34 B.X u.negShift u).trans_eq (dist7 u)
    rw [mean] at h₁
    linarith [distBd15 y' (stabProj B.X u.negShift), distBd15 (stabProj B.X u.negShift) (stabProj B.X u), hz.mean]
  have short : radius (stabProj B.X u) ≤ s.lam ^ 4 := (projBd (smMatCl B.X).1 (smMatCl B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (valNN _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAntiEq_2.le
  have e₆ : s.tiA 16 * s.tiA 16 ≤ s.tiA 1 * s.tiA 1 := mul_self_le_mul_self hAntiEq_2.le (anti.2.2.2 (by norm_num))
  have e₇ : s.tiA 1 * (10 * s.tiA 1) ≤ s.tiA 1 * 1 := by gcongr
  linarith
/-- 选取 a 使 a = a' + 1。 -/ theorem Arithmetic.Reg.lamBound_26 (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.Reg.srA.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F) (R D ε : ℝ), Arithmetic.Reg.InitH d 𝒮 B G ((Arithmetic.Reg.erA s) a) (s.lam ^ c) → Arithmetic.Reg.MvPIsLeft d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * (Arithmetic.Reg.sumEv s) * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ Arithmetic.Reg.MvPIsLeft d 𝒮 B y' (R + 4 * s.lam * (Arithmetic.Reg.sumEv s)) (D + s.lam ^ C') (ε + (Arithmetic.Reg.erA s) a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + (Arithmetic.Reg.erA s) a' * s.lam ^ 2 ∧ Arithmetic.Reg.MatAlg B y G ((Arithmetic.Reg.erA s) a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hAr2, label⟩ := Arithmetic.Reg.dLeArith hA h₀ c (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, proj⟩ := Arithmetic.Reg.bLeIsRat (n := n) hA h₀ 16 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label, proj, Arithmetic.Reg.errGtLam (d := d) (n := n) h₀ a' (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.injectiveLeErr (A := A) h₀, Arithmetic.Reg.injectiveBound hA h₀,
    Arithmetic.Reg.powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega) (Arithmetic.Reg.mvP3 (by intro _ _; omega)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.mulLeLam_4 h₀, Arithmetic.Reg.evalEqDep 2 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 4 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cLeLam 10 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 3 (C₁ + 42) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.antitoneBd, Arithmetic.Reg.powBdA19 40 0 a' (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.oneLeLam_2 (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.mulBd7 4 (a' + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))]
    with s label proj labelProj nodes prodEqCard drop sizes ht hl hl' hJA hJ' anti erA one tiA
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have hMulEq_85 : ∀ k, 1 ≤ k → s.tiA k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.tiA, pow_one, one_div]; gcongr)
  have hErr := hMulEq_85 16 (by norm_num)
  have lt : 20 ≤ s.lam * (Arithmetic.Reg.sumEv s) := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at erA hl
  have hAntiEq := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polyMvP 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * (Arithmetic.Reg.sumEv s)) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, rkEqSm (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := labelProj 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (stepH3 _).2 hz.cellA) e₀ e₁
  have c₁ := rkEqSm (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := rkEqSm (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := prodEqCard r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.cellA hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := injectiveDataMass (W := A.toGsGeo) (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).mom1 = z₀.mom1 := injectiveDataEq A.mass pos inj z₀ hz.cellA (fun i a => A.rank_act _ _ _) 0
  have small : |(ξ 0).mom1| ≤ 2 * s.tiA 16 := mean ▸ hz.mean
  have range : StepH (ξ 0) (r * s.polyMvP 16) := stepCondInjectiveData A.mass σ 0
  obtain ⟨y', rat, opTgt, lift⟩ := proj 𝒮 B.X (ξ 0).negShift _ _ uo ⟨_, dependsCoord _ _⟩ (IsRat.isMaxIffAlgMap hA fin range)
    (by linarith [rkEqSm (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.boxSubmodZMod C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (boxMod2 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, rkEqSm (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), rkEqSm (show C₂ ≤ C₁ + C₂ + 42 by omega), pow_nonneg l₀.le C₂]
  · exact (CAT0.distBd14 ((smMatCl B.X).1.projSmul (smMatCl B.X).2) y' (smMat11 B.X _)).trans
      (opTgt.trans (anti.2.2.2 (by norm_num)))
  ·
    have valE2 : LocU B.X := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).1
    refine (((shadow.depGt good).depGt red).depGt lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (eqvEqY valE2 (smMat11 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.stabProj B.X).mono (by linarith)
    have d₁ := (distBd3 p.1 (ξ 0).negShift (ξ 0)).trans_eq (dist7 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have rat4 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hRed3 := mul_le_mul_of_nonneg_right (Arithmetic.Reg.arithmeticLeLam l₀.le (by linarith)) hAntiEq.le
    have rationalAux_5 := mul_le_mul_of_nonneg_right erA l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hMulEq_85 21 (by norm_num)]
  ·
    have product : cPair z₀ (stabProj B.Y G) ≤ cPair (ξ 0) (stabProj B.Y G) := matrixBound_38 A.mass pos inj z₀ _ hz.cellA (fun i a => by
        rw [stepEq_22, ← mat11 (B.g (i + 1)) (L2F.ofLatEl (z₀.step a)), smMat11 B.Y G _ (B.mvPolynomialInl_2 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.filterLeB A.mass).1.trans hr') mean product
      opTgt (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right erA (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.depGt red).depGt hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have mvPLeRk : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, rkEqSm (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := distBd56 p.1 mvPLeRk (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFil p.1 z₀) (A.reduceFil p.1 z₀) _).trans ?_
    rw [dist_smul, dist_comm _ (A.reduceFil p.1 z₀)]
    linarith [hMulEq_85 21 (by norm_num)]
end
end
end

section -- P.M63468
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
/-- 证明 Arithmetic.Reg.InitH d 𝒮 B G ε' D。 -/
theorem Arithmetic.Reg.arithmeticInitCond {s : Sc} {𝒮 : Arithmetic.Reg.FamA A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : Arithmetic.Reg.InitH d 𝒮 B G ε D) (hε : ε ≤ ε') : Arithmetic.Reg.InitH d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
/-- 逐步推得关于Arithmetic.Reg.MvPIsLeft的断言。 -/
theorem Arithmetic.Reg.ratMono {s : Sc} (hs : Arithmetic.Reg.toAffPt2 s) {𝒮 : Arithmetic.Reg.FamA A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : Arithmetic.Reg.MvPIsLeft d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') : Arithmetic.Reg.MvPIsLeft d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lamStrictBd.le
  ⟨h.rat.mono hR hD, h.hDistBound_3, h.shadow.mono hε fun _ ⟨yo, sh, range, opTgt⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, opTgt.trans hl⟩⟩
/-- 逐点验证关于和的断言。 -/
theorem Arithmetic.Reg.resLam_3 {s : Sc} {p : Nat.Primes} (S : DenseD (p := p) (A.res p) n s.lam (Arithmetic.Reg.srMem s)) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (MSS → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (opTgt : dist y (S.evalEqZero2 (yo B.X)) ≤ δ)
    (lift : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist G (S.evalEqZero2 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (APF.RMA.box y (hiN (Arithmetic.Reg.srMem s) s.lam • G))) (APF.RMA.box y (hiN (Arithmetic.Reg.srMem s) s.lam • G)) ≤ e) :
    PderivGt S.T s j (e + 2 * δ + 2 * (hiN (Arithmetic.Reg.srMem s) s.lam * ε)) q' yo := by
  set ϱ := hiN (Arithmetic.Reg.srMem s) s.lam
  have hX := coord3 hq B.natural3
  have hY := locAux_13 (coord3 hq' B.natural2).1
  have close : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist (APF.RMA.box y (ϱ • G)) (S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j E))) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.coneMatEq, S.isoEqEq]
    refine (distBd _ _ _ _).trans (add_le_add opTgt ?_)
    rw [RMA.distE]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist (APF.RMA.box (yo (moveVar (B.g p) B.X)) (ϱ • S.T.G j E)) (APF.RMA.box (yo B.X) (ϱ • S.T.G j E)) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have hEImpl : FilterPrimesPrimes s (moveVar (B.g p)⁻¹ E) (lieLeNorm B.Y) := by
      have := hE.locA hY (B.g p)⁻¹
      rwa [show moveVar (B.g p)⁻¹ (lieLeNorm B.Y) = lieLeNorm B.Y from
        congrArg lieLeNorm ((congrArg (moveVar (B.g p)⁻¹) (B.mvPolynomialInl_2 p).symm).trans (eIdL _ _))] at this
    have exMatFull : (APF.RMA.box (yo (moveVar (B.g p) B.X)) (ϱ • S.T.G j E)) = B.g p • (APF.RMA.box (yo B.X) (ϱ • S.T.G j (moveVar (B.g p)⁻¹ E))) := by
      rw [isoWithEq, smul_comm, eqv _ _ hX, (S.T.eqvReflMat j hj).eqv _ _ hEImpl.1, zE4]
    have h₁ := close _ hEImpl
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [exMatFull, ← S.dist8, S.appTopEq]
    linarith [close E hE, dist_triangle4 (B.g p • S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j (moveVar (B.g p)⁻¹ E))))
      (B.g p • (APF.RMA.box y (ϱ • G))) (APF.RMA.box y (ϱ • G)) (S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j E)))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.valE2 hq hq').1 hXY.1 fun c => ((B.valE2 hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = moveVar g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = moveVar g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have hEImpl : FilterPrimesPrimes s (moveVar g⁻¹ E) (lieLeNorm B.Y) := eIdL g (lieLeNorm B.Y) ▸ hE.locA (hY.locA g) g⁻¹
  have shift : (mvPPoly2 (moveVar g B.X) fun ω => (p : ℕ) * lieLeNorm (moveVar g B.Y) ω) = moveVar g (moveVar (B.g p) B.X) := by
    rw [B.mvPolynomialInl]
    rfl
  have := box _ hEImpl
  rwa [← dist_smul g, isoWithEq, isoWithEq, smul_comm, eqv _ _ hX, eqv _ _ (hX.locA _), (S.T.eqvReflMat j hj).eqv _ _ hEImpl.1, zE4, ← shift] at this
include h₀
/-- 逐步推得与距离有关的存在性结论。 -/ theorem Arithmetic.Reg.mapsToE
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), Arithmetic.Reg.InitH d 𝒮 B G ε' D' → Arithmetic.Reg.MvPIsLeft d 𝒮 B y R D ε → Arithmetic.Reg.MatAlg B y G ς e →
    EvalGtNcard (ε + ε' + ς) fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGt (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [Arithmetic.Reg.subIff6, Arithmetic.Reg.arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, opTgt⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (Arithmetic.Reg.resLam_3 (𝒮 p) (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) B hj.le sh.eqv opTgt lift move).mono
    (by linarith), opTgt⟩
include hA
/-- 选取 a 使 a = 12 * b + 21。 -/ theorem Arithmetic.Reg.iterate (b : ℕ) (hb : 0 < b)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : 9 * b + 18 ≤ Arithmetic.Reg.srA.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), Arithmetic.Reg.InitH d 𝒮 B G ((Arithmetic.Reg.erA s) a) (s.lam ^ c) →
    ∃ y, Arithmetic.Reg.MvPIsLeft d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') ((Arithmetic.Reg.erA s) b) ∧ Arithmetic.Reg.MatAlg B y G ((Arithmetic.Reg.erA s) b) (3 * ((Arithmetic.Reg.erA s) b * s.lam) + 1))) := by
  obtain ⟨a₁, hAr2, honeA⟩ := Arithmetic.Reg.ackMem (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨a₂, hArBd, hstepA⟩ := Arithmetic.Reg.lamBound_26 (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArMvP, honeA⟩ := honeA c (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hHstepArith, hstepA⟩ := hstepA c (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6, honeA, hstepA,
    Arithmetic.Reg.evalE9 1 (2 * b + 3) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 1 (C₁ + C₂ + 2) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))]
    with s hs honeA hstepA hlam hJA 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP hHstepArith
  set ε := (Arithmetic.Reg.erA s) (b + (2 * b + 3)) with hε
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hε0 : 0 < ε := hs.valPos4 _
  set M := ⌊2 * (Arithmetic.Reg.sumEv s) ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpowA : 1 ≤ (Arithmetic.Reg.sumEv s) ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hPowEqLtFloorAddOne : 2 * (Arithmetic.Reg.sumEv s) ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hCardLePow : (M : ℝ) ≤ (Arithmetic.Reg.sumEv s) ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * (Arithmetic.Reg.sumEv s) ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ (Arithmetic.Reg.sumEv s) (2 * b + 2)]
    push_cast
    nlinarith
  have normLeEval : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * (Arithmetic.Reg.sumEv s)) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ (Arithmetic.Reg.erA s) b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ (Arithmetic.Reg.sumEv s) ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hCardLePow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.pow20 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * (Arithmetic.Reg.sumEv s)) ≤ s.lam * (4 * s.lam * (Arithmetic.Reg.sumEv s)) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * (Arithmetic.Reg.sumEv s)) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lamBd7 (show 2 < 3 by omega), hs.oneLeLam 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lamBd8 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : (Arithmetic.Reg.erA s) b ^ 2 = (Arithmetic.Reg.erA s) (2 * b) := by rw [Arithmetic.Reg.erA, Arithmetic.Reg.erA, ← pow_mul, mul_comm]
  refine (existsValCond (M := M) (N := fun y => radius y ^ 2) (N₀ := ((Arithmetic.Reg.sumEv s) * s.lam) ^ 2)
    (κ := (Arithmetic.Reg.erA s) (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => Arithmetic.Reg.MvPIsLeft d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * (Arithmetic.Reg.sumEv s))) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (ValH := fun y => Arithmetic.Reg.MatAlg B y G ((Arithmetic.Reg.erA s) b) (3 * ((Arithmetic.Reg.erA s) b * s.lam) + 1))
    (by have := hs.valPos4 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, Arithmetic.Reg.ratMono hs hy (normLeEval i hi).1 (normLeEval i hi).2.1 (normLeEval i hi).2.2, move⟩
  · have h₁ : (Arithmetic.Reg.sumEv s) ^ (2 * b + 2) * (Arithmetic.Reg.erA s) (2 * b) = (Arithmetic.Reg.sumEv s) ^ 2 := by
      have := hs.pow20 (2 * b) 0
      rw [zero_add, Arithmetic.Reg.erA, Arithmetic.Reg.erA, pow_zero] at this
      rw [pow_add, mul_right_comm, Arithmetic.Reg.erA, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hPowEqLtFloorAddOne (half_pos (mul_pos (hs.valPos4 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, sqrtLog_7⟩ := honeA 𝒮 j hj B G (Arithmetic.Reg.arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (valNN _) sqrtLog_7 2⟩
  · intro i hi y hy sqrtLog_7
    obtain ⟨hR, hD, he⟩ := normLeEval i hi
    have hLamEqAbsLeOfSqLeSq : radius y ≤ (Arithmetic.Reg.sumEv s) * s.lam := (abs_le_of_sq_le_sq' sqrtLog_7 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', sFinA, move⟩ := hstepA 𝒮 j hj B G y _ _ _ (Arithmetic.Reg.arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega))) hy hR
      (by linarith) (by linarith [hs.mulLeOne2 hb]) (by nlinarith)
    rcases le_or_gt Ψ (((Arithmetic.Reg.erA s) b * s.lam) ^ 2) with small | largeAux
    · have : √Ψ ≤ (Arithmetic.Reg.erA s) b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.valPos4 b) hl).le, small⟩
      exact .inl (EvalGtNcard.mono move (hs.powLeLeOneInvPosLe (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', Arithmetic.Reg.ratMono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at largeAux
      linarith [mul_le_mul_of_nonneg_right (hs.mulBd8 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam), mul_pos hε0 (pow_pos hl 2)]
/-- 选取 a 使 a = 13 * a' + 34。 -/ theorem Arithmetic.Reg.starE {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : 9 * a' + 27 ≤ Arithmetic.Reg.srA.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (Arithmetic.Reg.SubIffFamCond_3 d n C₀ j a c → Arithmetic.Reg.KeepKeep d n C₀ j a' C')) := by
  obtain ⟨a, hAr2, hitAux⟩ := Arithmetic.Reg.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArBd, hitAux⟩ := hitAux c (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6, Arithmetic.Reg.famZMod_3 (n := n) h₀ h, hitAux, Arithmetic.Reg.mapsToE (d := d) (n := n) h₀,
    Arithmetic.Reg.oneLeLam_2 (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))]
    with s hs lamAux_116 hitAux hper one 𝒮
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  obtain ⟨B, G, hG⟩ := lamAux_116 𝒮
  obtain ⟨y, hy, move⟩ := hitAux 𝒮 j hj B G (Arithmetic.Reg.arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBd26 a') hs.lamStrictBd.le
  refine ⟨B.natural3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (Arithmetic.Reg.arithmeticInitCond hG (hs.powLeLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBd26 a', hs.valPos4 (a' + 1)]) fun p ⟨yo, sh, hp, opTgt⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), opTgt.trans (by linarith)⟩⟩
end
end
end
