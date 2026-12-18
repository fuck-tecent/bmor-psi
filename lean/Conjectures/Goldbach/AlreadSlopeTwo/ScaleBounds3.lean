import Conjectures.Goldbach.AlreadSlopeTwo.OrbitSplitting
import Conjectures.Goldbach.AlreadSlopeTwo.GeneralPosition
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds2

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

/-! 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 对不同素数处的剩余几何统一选取点与约化映射。 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 -/

section -- P.M19983
noncomputable section
namespace Arithmetic
open modularCard
section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
/-- 证明 Computable fun a => f a + g a。 -/ theorem coeffEq (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
/-- 证明 Computable fun a => f a * g a。 -/ theorem coeffMemW (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
/-- 证明 Computable fun a => f a ^ g a。 -/ theorem computableGtPow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
/-- 证明 Computable fun _ : α => c。 -/ theorem computableGtC (c : ℕ) : Computable fun _ : α => c := Computable.const c
/-- 证明矩阵的等式。 -/ theorem computableGt_47 {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lamEqMatrix (d a) (t a) :=
  coeffMemW (coeffMemW (computableGtC 22) (coeffEq ht (computableGtC 2))) (computableGtPow (computableGtC 2) (coeffEq hd (computableGtC 2)))
/-- 证明 Computable fun a => lamE s (d a) (t a)。 -/
theorem computableGtLamEq (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lamE s (d a) (t a) :=
  coeffMemW (coeffMemW (computableGtC (40 * (s + 1))) (coeffEq ht (computableGtC 2))) (computableGtPow (computableGtC 2) (coeffEq hd (computableGtC 2)))
/-- 证明Computable的等式。 -/ theorem computableGt_35 (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => powEqMul (d a) (r a) s (l a) (m a) (κ a) :=
  coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hd) (computableGtPow hr (computableGtC 4)))
    (coeffEq (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow (coeffEq hm (computableGtC 1)) (computableGtC 2))) (coeffEq (coeffEq hl (computableGtC s)) (computableGtC 1)))
      (coeffMemW (computableGtPow (coeffMemW (computableGtC 8) hd) (coeffEq hd (computableGtC 1))) (coeffEq hκ (computableGtC 1))))
/-- 证明Computable的等式。 -/ theorem computableGtMatrix_2 {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (hJA : Computable J) (hQ : Computable Q) : Computable fun a => matrixAux_63 cF (d a) (t a) (J a) (Q a) :=
  coeffEq (coeffEq (coeffEq (coeffMemW (computableGt_47 hd ht) (hc.comp hd (computableGt_47 hd ht))) hJA) hQ) (computableGtC 1)
end Calculus
/-- 由 obtain 推出 AbcStatement.ComputableRelativeAbc。 -/
theorem abcStatementComputableRelativeAbc_7 {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (mvPolyBound : Computable constantSizeC) (isAdicCompleteSpan : Computable blockSize)
    (cc : Computable₂ cF) (hM : ComputableMonotoneCond_4) (hE : ComputableCond_25) (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) : AbcStatement.ComputableRelativeAbc := by
  obtain ⟨B, cBImpl, mBImpl, hB⟩ := hM
  obtain ⟨s, memSupportIffCoeffSum, kf, cm, mat23, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))
  have cl := computableGtLamEq s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (cm.comp cl) (mat23.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize (k a.1 a.2) := isAdicCompleteSpan.comp hk
  have h2 : Computable fun a : ℕ × ℕ => constantSizeC (blockSize (k a.1 a.2)) := mvPolyBound.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (constantSizeC (blockSize (k a.1 a.2))) := cBImpl.comp h2
  refine ⟨fun d t => matrixAux_63 cF d t ((B (constantSizeC (blockSize (k d t))) + B (constantSizeC (blockSize (k d t))) + 1) * constantSizeC (blockSize (k d t)))
    (((B (constantSizeC (blockSize (k d t))) + 1) * constantSizeC (blockSize (k d t)) + 1) * blockSize (k d t)),
    computableGtMatrix_2 cc Computable.fst Computable.snd (coeffMemW (coeffEq (coeffEq h3 h3) (computableGtC 1)) h2)
      (coeffMemW (coeffEq (coeffMemW (coeffEq h3 (computableGtC 1)) h2) (computableGtC 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPEqZero2 _ _
  obtain ⟨𝒯, hT, h⟩ := existsConstantSizeCBlockSize hC hO hF hA hG hd (hs (lamE s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (mBImpl (hT T hT').2) (mBImpl (hT T hT').2)
end Arithmetic
end
end

section -- P.M41979
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA ShareSmul
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Γ : Type} [W.IsDense]
/-- 逐步推得 √x ≤ (Arithmetic.Reg.erA s) b * s.lam。 -/ private theorem Arithmetic.Reg.lamBound_31 (c : ℝ) (b : ℕ)
    (hT : c ≤ Arithmetic.Reg.srA.T) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ x : ℝ,
    x ≤ c * (Arithmetic.Reg.sumEv s) * (Arithmetic.Reg.erA s) (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ (Arithmetic.Reg.erA s) b * s.lam := by
  filter_upwards [Arithmetic.Reg.powBdA19 c 1 (2 * b) hT, Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.cLeLam 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show (Arithmetic.Reg.erA s) b ^ 2 = (Arithmetic.Reg.erA s) (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
/-- 选取 a 使 a = 2 * a' + 4。 -/ theorem Arithmetic.Reg.distLePolyIff (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 5 ≤ Arithmetic.Reg.srA.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)) (j : ℕ), j < n →
    ∀ B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)), ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E)) ≤ 1) ∧
      (radius (polyIff (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z)) ≤ (Arithmetic.Reg.erA s) a * s.lam →
        sm7 T j ((Arithmetic.Reg.erA s) a' * s.lam) (locA3 B.smZMod5 (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.arithmeticSubIff_9 h₀, Arithmetic.Reg.arithmeticSubIff_10 n C₀, Arithmetic.Reg.kLtPow n h₀, Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.lamBound_31 40 (a' + 1) (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.powBdA19 3 0 a' (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.oneLeLam_2 (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.oneLeLam_2 (2 * (a' + 1) + 1 + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s hp ok sz ⟨ht, htlAux, _⟩ root last one one' p W _ T j hj B
  clear hAddLeArith_2
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := Arithmetic.Reg.distLeLam (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [dimA] at opTgt main
  refine ⟨z, sr8, fun E hE => (opTgt E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * (Arithmetic.Reg.sumEv s) * ((Arithmetic.Reg.erA s) (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < (Arithmetic.Reg.sumEv s))])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
/-- 选取 a 使 a = 4 * a' + 10。 -/ theorem Arithmetic.Reg.polynomialIffLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : 4 * a' + 11 ≤ Arithmetic.Reg.srA.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)) (j : ℕ), j < n →
    ∀ (B : Box (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (s.logLeRk2 n C₀ 1)) (δ : ℝ) (yh), SubmodSubmodCondCond T j δ yh → ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) → dist z (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) ≤ 4 * δ + 1) ∧
      (δ ≤ (Arithmetic.Reg.erA s) a * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z)) ≤ (Arithmetic.Reg.erA s) a * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z))) ≤ (Arithmetic.Reg.erA s) a * s.lam →
        ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) → dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z)) (T.q j E) ≤ (Arithmetic.Reg.erA s) a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.arithmeticSubIff_9 h₀, Arithmetic.Reg.arithmeticSubIff_10 n C₀, Arithmetic.Reg.kLtPow n h₀, Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.lamBound_31 320 b (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.lamBound_31 572 c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.powBdA19 17 0 a' (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.oneLeLam_2 (2 * b + 1 + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.antitoneBd, Arithmetic.Reg.evalEqDep (2 * √(n + 1)) (Arithmetic.Reg.addLeSubring_12 n)] with
    s hp ok sz ⟨ht, htlAux, _⟩ root algebraMapEqZero_3 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear hAddLeArith_2
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := Arithmetic.Reg.lamLeSubmodZMod (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, dimA] at opTgt main
  refine ⟨z, sr8, fun E₁ E₂ h₁ h₂ => (opTgt E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := (Arithmetic.Reg.erA s) (2 * b + 1 + 1) * s.lam with hx
  have idealQuotient : x ≤ (Arithmetic.Reg.erA s) b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have pointSubmod_2 : (Arithmetic.Reg.erA s) b * s.lam ≤ (Arithmetic.Reg.erA s) c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have isSymmOneUnivEq : (Arithmetic.Reg.erA s) b * s.lam ≤ s.lam * (Arithmetic.Reg.sumEv s) := by
    have : (Arithmetic.Reg.erA s) b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * (Arithmetic.Reg.sumEv s) * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := algebraMapEqZero_3 (22 * ((Arithmetic.Reg.erA s) b * s.lam) * (4 * (s.lam * (Arithmetic.Reg.sumEv s)) + 22 * ((Arithmetic.Reg.erA s) b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * ((Arithmetic.Reg.erA s) b * s.lam)) (s.lam * (Arithmetic.Reg.sumEv s)) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hMulLeMulOfNonnegRightEq_24 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hMulLeMulOfNonnegRightEq_24
  linarith
end
end
end

section -- P.M40593
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.Lift
variable [Arithmetic.Reg.srA]
open RMA
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense]
end Shadow
/-- 以 2 * s.lam 为上界。 -/ theorem Arithmetic.Reg.lamBound_21 {s : Sc} (h : 0 ≤ s.lam) : (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ (Arithmetic.Reg.srMem s) := sq_nonneg _
  rw [toNNRealSubm3, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
end
end
end

section -- P.M50577
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {lam η : ℝ} (S : DenseD sm29 n lam η)
end Inc
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 利用单调性证明与对数有关的存在性结论。 -/ theorem Arithmetic.Reg.submodMatrixLeLam (c : ℕ)
    [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeAr : 36 * c + 183 ≤ Arithmetic.Reg.srA.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (Arithmetic.Reg.sumEv s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (Arithmetic.Reg.sumEv s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA c ∧
      radius w ≤ 3 * radius z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ EvalGtNcard (s.tiA c) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e) := by
  obtain ⟨C₁, hAr2, pre⟩ := Arithmetic.Reg.exSubIffIsRat hA h₀ (c + 3) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, proj⟩ := Arithmetic.Reg.bLeIsRat (n := n) hA h₀ (c + 3) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre, proj, Arithmetic.Reg.isRelBind (n := n) hA h₀ (c + 3) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.smBd4 h₀,
    Arithmetic.Reg.cLeLam 18 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 1 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 3 m (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.lamBd4 5 0 c (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.antitoneBd]
    with s pre proj isRelBind idealLeOne hl tendstoGtCoeff ht hm hJA small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' partEnt hz hR hD fix
  clear hAddLeAr hAr2 hArBd
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : s.tiA (c + 3) ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le (c + 3))
  have real90 : 5 * s.tiA (c + 3) ≤ s.tiA c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m := ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (Arithmetic.Reg.sumEv s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (Arithmetic.Reg.sumEv s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), rkEqSm (show c + 1 ≤ c + 2 by omega), rkEqSm (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logE7 B hq hq'] at partEnt ⊢
  obtain ⟨v, hPreAr2, hPreArith_3, hPreAr⟩ := pre (fun i => B.g (toNNRealSubm i) • z) R D B.I (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (rkEqSm (by omega))) hD partEnt (Arithmetic.Reg.lamBound_21 (by linarith))
  obtain ⟨u, hProjSz, hSymbol_5, hProjSz2⟩ := proj 𝒮 (smSz B.I) v _ _ (fun p => (APF.RMA.box (hZImpl p.1 (fun i => (toNNRealSubm i : ℤ))
    (fun i => B.g (toNNRealSubm i) • valueNonpos p) 6) (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam • negFil (𝒮 p).W B.I))) (smSz4 _).1 hPreAr2 (by linarith)
    (by linarith)
  have hLoc3 : Loc B.smZMod5 := Loc.locA ⟨_, dependsCoord q B.natural3⟩ _
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := proj 𝒮 B.smZMod5 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B (valueNonpos p)) hLoc3 hProjSz
    (by linarith) (by linarith)
  have hAr3 := isRelBind 𝒮 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B (valueNonpos p)) hProjSz (by linarith) (by linarith)
  have hSubmodZModEq_4 := isRelBind 𝒮 w _ _ (fun p => stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B (valueNonpos p))) sm67 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (sm67.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hPreAr.depGt hProjSz2).depGt hBoxRat).depGt hAr3).depGt hSubmodZModEq_4).mono (by linarith) ?_⟩
  ·
    have cc := (smMatCl (X := A.M.F) B.smZMod5).1.projSmul (smMatCl B.smZMod5).2
    rw [← dist_smul (B.g 6), loc3, smul_inv_smul]
    exact ((CAT0.distBd14 cc w (CAT0.projMem cc u)).trans hBoxRat_2).trans (by linarith [pos (c + 3)])
  · have genEq : ∀ (g : MixRen) (y : A.M.F), radius (g • y) = radius y := fun g y => by
      rw [radius, radius, ← dist_smul g y, valEqZero4]
    have h₁ := Lift.distLeMulNNRealLe B.smZMod5 u
    have h₂ := Lift.distLeMulNNRealLe (smSz B.I) v
    simp only [genEq, Fin.sum_univ_three] at hPreArith_3 ⊢
    unfold radius at h₁ h₂ hPreArith_3 ⊢
    linarith [dist_triangle w (stabProj B.smZMod5 u) 0, dist_triangle u (stabProj (smSz B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).evalEqZero2 (B.g (toNNRealSubm i) • valueNonpos p)
    rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), DenseD.coneMatEq, DenseD.isoEqEq, DenseD.smId10, DenseD.appIncGt _ (injGtCl (idealLeOne p))] at h₂
    have lab : ∀ g : MixRen, dist (A.reduceFil p.1 (g • z)) ((𝒮 p).evalEqZero2 (g • valueNonpos p)) = dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) :=
      fun g => by rw [res7, DenseD.appTopEq, dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [res7, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end
end
end

section -- P.M74777
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.Reg.srA]
open RMA
/-- 用多项式估计证明平方根的比较关系。 -/
theorem Arithmetic.Reg.arithmeticSubIff_5 : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, (Arithmetic.Reg.sumEv s)⁻¹ / 2 ≤ √(winMass (Arithmetic.Reg.srMem s)) ∧ √(winMass (Arithmetic.Reg.srMem s)) ≤ (Arithmetic.Reg.sumEv s)⁻¹ := by
  filter_upwards [Arithmetic.Reg.arSubIff2, Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s h ht
  have h0 : 0 < (Arithmetic.Reg.sumEv s)⁻¹ := by positivity
  have e : (Arithmetic.Reg.srMem s) = (Arithmetic.Reg.sumEv s)⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBd2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith
section ValMvPH
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstsAux W n lam η)
end ValMvPH
end
end
end

section -- P.M26725
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K}
/-- 清除分母后证明 20 ≤ s.lam 等条件。 -/ private theorem Arithmetic.Reg.lamBound_30 (c : ℕ)
    (hAddLeAr : 14 * c + 7 ≤ Arithmetic.Reg.srA.be) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.tiA (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.tiA (c + 1) ^ 2 := by
  filter_upwards [Arithmetic.Reg.cLeLam 20 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 64 (14 * c + 6) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s hl hJ₁ hJA
  clear hAddLeAr
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.tiA, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.tiA (c + 1) ^ 2 := by rw [Sc.tiA, inv_pow]; field_simp; ring
/-- 以 100 * (m + 1) 为上界。 -/ theorem Arithmetic.Reg.split (c : ℕ)
    (hAddLeAr : 14 * c + 7 ≤ Arithmetic.Reg.srA.be) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : MSS → Γ) (Z : MSS → Δ) (x ptSm z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ mvPolyAux_1018 ξ : L2F L.S),
    UnivFilterH ν s.J⁻¹ → s.tiA c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → LocU E → Indep E Z →
    (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ s.tiA (c + 1)) → IsPolar x₀ → StabFix E x₀ →
    (∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) → StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalEq_14 c₀ χ) x₀ ≤ 3 →
    L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018 → StepH mvPolyAux_1018 R → L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ → StepH ξ (2 * R) →
    dist (L.evalEq_14 c₀ ξ) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [Arithmetic.Reg.lamBound_30 c (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s ⟨hl, hJA, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x ptSm z x₀ c₀ χ mvPolyAux_1018 ξ
    hν hValuePos_4 hR _ hE hi hx n₀ f₀ hz hχ fin stepSub_4 opTgt distLeMul2 h₀ r₀ h r
  clear hAddLeAr
  have pos : 0 < s.lam := by linarith
  have hLeTransEq_21 : 0 ≤ ϑ := le_trans (by unfold Sc.tiA; positivity) hValuePos_4
  have hLamEqBy_3 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hValuePos_4 (by positivity))
    rw [Sc.tiA, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.tiA (c + 1) ≤ 1 / 20 := by
    rw [Sc.tiA, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact InjNat.distLeAdd_8 hν (by positivity) (one_le_pow₀ (by linarith)) hLamEqBy_3 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin stepSub_4
    opTgt distLeMul2 h₀ r₀ (submodMatrix_47 L hLeTransEq_21 (fun i => (hz i).1) h₀) h r
end
end
end

section -- P.M53888
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.Reg.srA]
open RMA
/-- 清除分母后证明 0 < s.tiA 16 等条件。 -/
theorem Arithmetic.Reg.lamPos_2 : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, 0 < s.tiA 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiA 16 := by
  filter_upwards [Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 4 21 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s hl hJA
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.tiA; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiA 16 := by rw [Sc.tiA, inv_pow]; field_simp; ring
/-- 逐步推得半径的比较关系。 -/
theorem Arithmetic.Reg.arithmeticSubIff_11 : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : MSS → Δ)
    (z : ι → W.M.F) (mvPolyAux_1018 : L2F L.S), UnivFilterH ν s.J⁻¹ → (∀ i, StabFix Z (z i) ∧ StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCond ν (s.tiA 16) z mvPolyAux_1018 → StepH mvPolyAux_1018 (s.lam ^ 5) →
    LowAct L ν (s.tiA 16) (s.lam ^ 5) (s.tiA 17) (20 * √(m + 1)) Z z (L.evalEq_14 0 mvPolyAux_1018) := by
  filter_upwards [Arithmetic.Reg.split 16 (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.lamPos_2,
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hs ⟨hValuePos_4, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z mvPolyAux_1018 hν hz h₀ r₀
    Γ _ E x ptSm x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg opTgt distLeMul2 hg
  have hm : 0 ≤ m := (valNN _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, StepH (APF.RMA.box (ptSm i) (z i)) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exMatIsUnit hν hValuePos_4 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x ptSm z x₀ 0 χ mvPolyAux_1018 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg opTgt distLeMul2 h₀ r₀ h r
  have close' : dist (L.evalEq_14 0 ξ) (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018)) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := distBound_69 L hValuePos_4.le g h h hg ⟨_, _, hν, hValuePos_4, by positivity, hπ, range⟩ 0
  linarith [distBound_51 g (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018)) (L.evalEq_14 0 ξ), dist_comm (L.evalEq_14 0 ξ) (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018))]
end
end
end

section -- P.M86183
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include h₀
include hA
/-- 选取 C' 使 C' = 5。 -/ theorem Arithmetic.Reg.supportMonomLeLam
    [Arithmetic.Reg.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ ((Arithmetic.Reg.sumEv s) + 1) D₁ →
    IsRat d y₂ ((Arithmetic.Reg.sumEv s) + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.IsFinGenerated z ∧ BinFm.IntStep z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mom1| ≤ 2 ∧ d.D z ≤ lo (Arithmetic.Reg.srMem s) s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ a b, dist (A.reduceFil p.1 z) (toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam • (APF.RMA.box a b)) ≤
        lo (Arithmetic.Reg.srMem s) s.lam * (dist (A.reduceFil p.1 y₁) a + dist (A.reduceFil p.1 y₂) b) + 3) := by
  obtain ⟨C', hAr2, prodMulDistribHprod⟩ := Arithmetic.Reg.isRatBd hA h₀ 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [prodMulDistribHprod, Arithmetic.Reg.arSubIff2,
    Arithmetic.Reg.evalE9 8 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd2] with s prodMulDistribHprod hw h8Aux ⟨ht, htlAux, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hPowBd73 hPowBd75
  clear hAr2
  rw [pow_one] at prodMulDistribHprod h8Aux
  have hlo : 0 ≤ lo (Arithmetic.Reg.srMem s) s.lam := by linarith [hw.mulBd2]
  have e : (toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam : ℝ) = lo (Arithmetic.Reg.srMem s) s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hPowBd73 hPowBd75
  obtain ⟨z, fin, cellA, hD, opTgt, mean⟩ := (hw₀.smul hA (toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam)).inlBd hA one_pos
    (Nat.le_ceil (toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam * ((Arithmetic.Reg.sumEv s) + 1 + ((Arithmetic.Reg.sumEv s) + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, suppMonomialIff.1 cellA, ?_, by simpa using mean, e ▸ hD, hred.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ (Arithmetic.Reg.sumEv s) + 1 + ((Arithmetic.Reg.sumEv s) + 1) + 1 by linarith)
    nlinarith
  · have hti : lo (Arithmetic.Reg.srMem s) s.lam * s.tiA 1 ≤ 1 := by
      rw [Sc.tiA, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (distBd3 p.1 _ _).trans opTgt
    rw [AGG.resE] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (distBd _ _ a b))
    have h₅ := dist_triangle (A.reduceFil p.1 z) (toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam • A.reduceFil p.1 w) (toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam • (APF.RMA.box a b))
    rw [RMA.distE, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
/-- 利用单调性证明对数的比较关系。 -/ theorem Arithmetic.Reg.sumLeDist (C₁ : ℝ)
    [Arithmetic.Reg.Bd (C₁ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    EvalGtNcard (2 * s.tiA 1) fun p => ∀ x, dist (A.reduceFil p.1 ((dExtIff z R hf hz).rHBd (atTopElim (Q, 1))))
      ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) x Q)) ≤ ∑ v, dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (x v)) + 1 := by
  filter_upwards [Arithmetic.Reg.sumLeD hA h₀ 5 (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.logLeSubm2 h₀ C₁, Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.lamBd2]
    with s hSLeUniv hdvd ⟨_, _, _, anti⟩ ⟨ht, htlAux, hLamEqDivEqMulInv⟩ 𝒮 k z R Q hf hz hQ hk hR diffExp hD
  have hl : 2 ≤ s.lam := ht.trans htlAux
  have dEqAdd : ((dExtIff z R hf hz).sumR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (dExtIff z R hf hz).sumR = k * R := by simp [BinFm.Data.sumR, dExtIff, dAux]
    rw [this, Nat.cast_mul]
    gcongr
  have hSLeUniv := hSLeUniv (dExtIff z R hf hz) (dEqAdd.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hSLeUniv.depGt (hdvd k Q hQ hk diffExp)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
    let D := dAux (M := (A.res p.1).M) (injGtOnePt _ p.1 hkp) (fun v => A.reduceFil p.1 (z v)) R
      fun v => AGG.suppRes _ (hz v)
    have off : D.saMvP ((Q : ℤ), (1 : ℤ)) := dAux3 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := distBd21 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.tiA 5 ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((dExtIff z R hf hz).H : ℝ) * (dExtIff z R hf hz).sumR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end
end
end

section -- P.M59837
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
open APF APF.ResGeo
section
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)
/-- 要求存在满足乘方条件的 y。 -/
def Arithmetic.Reg.SubIffFamCond_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((Arithmetic.Reg.sumEv s) + 1) (s.lam ^ c) ∧ Arithmetic.Reg.RedFun 𝒮 ((Arithmetic.Reg.erA s) a) ((Arithmetic.Reg.erA s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
/-- 将 rat、lift 等组织成一组数据。 -/
structure Arithmetic.Reg.InitH {s : Sc} (𝒮 : Arithmetic.Reg.FamA A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G ((Arithmetic.Reg.sumEv s) + 1) D
  lift : Arithmetic.Reg.RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm B.Y)
  off : ∃ I, RenamingDisjoint I G ∧ coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) B.natural3 ∉ I
/-- 将 rat、hDistBound_3 等组织成一组数据。 -/
structure Arithmetic.Reg.MvPIsLeft {s : Sc} (𝒮 : Arithmetic.Reg.FamA A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistBound_3 : dist y (stabProj B.X y) ≤ s.tiA 2
  shadow : EvalGtNcard ε fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧ StepH (yo B.X) R ∧ dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam
/-- 记录与距离有关的约束。 -/ def Arithmetic.Reg.MatAlg {s : Sc} {j : ℕ} (B : boxInitCond s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  EvalGtNcard ς fun p : sm12 C₀ s.J => dist (B.g p.1 • (APF.RMA.box (A.reduceFil p.1 y) (hiN (Arithmetic.Reg.srMem s) s.lam • A.reduceFil p.1 G)))
    (APF.RMA.box (A.reduceFil p.1 y) (hiN (Arithmetic.Reg.srMem s) s.lam • A.reduceFil p.1 G)) ≤ e
variable (n C₀)
/-- 要求存在 l 使 IsRat d y (s.lam ^ 3) (s.lam ^ c)。 -/
def Arithmetic.Reg.KeepKeep (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ 𝒮 : Arithmetic.Reg.FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcard ((Arithmetic.Reg.erA s) a) fun p => ∃ yo, sm7 (𝒮 p).T j ((Arithmetic.Reg.erA s) a * s.lam) yo ∧
    PderivGt (𝒮 p).T s j ((Arithmetic.Reg.erA s) a * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo (coordVar (s.logLeRk2 n C₀ (ex n j + 1)) l))) ≤ (Arithmetic.Reg.erA s) a * s.lam
/-- 要求存在 l 使 IsRat d y (s.lam ^ 4) (s.lam ^ c)。 -/
def Arithmetic.Reg.SubIffFamCond_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ 𝒮 : Arithmetic.Reg.FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcard ((Arithmetic.Reg.erA s) a) fun p => ∃ yh, SubmodSubmodCondCond (𝒮 p).T j ((Arithmetic.Reg.erA s) a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yh E)) ≤ (Arithmetic.Reg.erA s) a * s.lam
/-- 要求存在 l 使 IsRat d y (s.lam ^ 5) (s.lam ^ c)。 -/
def Arithmetic.Reg.SubIffFam (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ 𝒮 : Arithmetic.Reg.FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    Arithmetic.Reg.RedFun 𝒮 ((Arithmetic.Reg.erA s) a) ((Arithmetic.Reg.erA s) a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
end
end
end

section -- P.M78082
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 清除分母后证明平方根的比较关系。 -/ theorem Arithmetic.Reg.mulLeLam_3 (hn : 0 < n) (κ : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] (hAddLeArith_2 : κ + 3 ≤ Arithmetic.Reg.srA.al) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, √(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s)) ≤ 1 / 16 ∧
    12 * (Arithmetic.Reg.sumEv s) ^ κ ≤ lo (Arithmetic.Reg.srMem s) s.lam * (√(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s))) ∧ (Arithmetic.Reg.srMem s) ≤ 1 / √(Arithmetic.Reg.sumEv s) := by
  filter_upwards [Arithmetic.Reg.arSubIff2, Arithmetic.Reg.arithmeticSubIff_5,
    Arithmetic.Reg.evalE9 (768 * √n) (κ + 2) (Arithmetic.Reg.mulLeSubring_6 n) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd2] with s hw ⟨w₁, w₂⟩ hl ⟨ht, htlAux, _⟩
  clear hAddLeArith_2
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √(Arithmetic.Reg.sumEv s) := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < (Arithmetic.Reg.sumEv s) := by linarith
  have hst : √(Arithmetic.Reg.sumEv s) ≤ (Arithmetic.Reg.sumEv s) := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : (Arithmetic.Reg.sumEv s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * (Arithmetic.Reg.sumEv s) ^ κ = 768 * √n * (Arithmetic.Reg.sumEv s) ^ (κ + 2) / 2 * ((Arithmetic.Reg.sumEv s)⁻¹ / 2 / (16 * √n * (Arithmetic.Reg.sumEv s))) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s))) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.mulBd2
  · calc (Arithmetic.Reg.srMem s) = (Arithmetic.Reg.sumEv s)⁻¹ * (Arithmetic.Reg.sumEv s)⁻¹ := sq _
      _ ≤ 1 * (Arithmetic.Reg.sumEv s)⁻¹ := by gcongr
      _ ≤ 1 / √(Arithmetic.Reg.sumEv s) := by rw [one_mul, one_div]; gcongr
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 C' 使 C' = 5。 -/ theorem Arithmetic.Reg.logPos3
    [Arithmetic.Reg.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : Arithmetic.Reg.IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFinGenerated (z v)) ∧ (∀ v, BinFm.IntStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mom1| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo (Arithmetic.Reg.srMem s) s.lam * (D₁ + D₂ + s.lam ^ C')) ∧ EvalGtNcard (ε₁ + ε₂ + s.tiA 1) fun p => ∀ v,
        dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (U.x p v)) ≤ lo (Arithmetic.Reg.srMem s) s.lam * (ε₁ + ε₂) + 3) := by
  obtain ⟨C', hAr2, hlab⟩ := Arithmetic.Reg.supportMonomLeLam hA h₀
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hlab, Arithmetic.Reg.arSubIff2,
    Arithmetic.Reg.cLeLam 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s hlab hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hPowBd73 hPowBd75
  clear hAr2
  obtain ⟨z, R, fin, int, hR, mean, hD, opTgt⟩ := hlab _ _ _ _ U.isRat4 U.isRat5 hPowBd73 hPowBd75
  refine ⟨fun v => U.g v • z, R, fun v => fin.valStrictBd _, fun v => suppMonomialIff.1
    ((stepH3 (U.g v)).2 (suppMonomialIff.2 int)), hR, fun v => by rwa [(actIndEq _ _).2], ?_, ?_⟩
  · exact sumLeMul5 fun v => (d.actAbsEq (U.g v) fin).trans_le hD
  · refine ((U.leRfl_3.depGt U.lift₂).depGt opTgt).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [res7]
    refine distBd48 (𝒮 p) hj hα U.locA12 U.locA4 (fun E E' hE hEImpl => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [APF.ResGeo.TranscendentalEval.lab, DenseD.isoEqEq, DenseD.coneMatEq]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo (Arithmetic.Reg.srMem s) s.lam := by linarith [hw.mulBd2]
    gcongr
    exacts [h₁ E hE, h₂ E' hEImpl]
/-- 选取 C' 使 C' = 21。 -/ theorem Arithmetic.Reg.admEqRange (C₁ : ℝ)
    [Arithmetic.Reg.Bd (C₁ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : Arithmetic.Reg.IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo (Arithmetic.Reg.srMem s) s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (radius h * (∑ v, a v - radius h))) ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => (∀ v, k * |a v - radius (U.x p v)| ≤ k * (lo (Arithmetic.Reg.srMem s) s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) (U.x p) Q)) ≤ k * (lo (Arithmetic.Reg.srMem s) s.lam * (ε₁ + ε₂) + 6)) := by
  obtain ⟨c₁, hAr2, hlab⟩ := Arithmetic.Reg.logPos3 (n := n) hA h₀
  obtain ⟨c₂, hArBd, hRkE⟩ := Arithmetic.Reg.logBd40 hA 2
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hlab, hRkE, Arithmetic.Reg.sumLeDist (n := n) hA h₀ C₁, Arithmetic.Reg.arSubIff2,
    Arithmetic.Reg.lamBd 1 c₁ (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 2 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.cLeLam 4 (Arithmetic.Reg.xLeSr (by norm_num))]
    with s hlab hRkE hred hw hc₁ hEqAux_41 ⟨_, _, hLamEqDivEqMulInv⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk existsDenCast hQ diffExp hα hPowBd73 hPowBd75
  clear hAr2 hArBd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo (Arithmetic.Reg.srMem s) s.lam := by linarith [hw.mulBd2]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJA two_ne_zero
  have hPowEqHalfLeSelf : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJA (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, opTgt⟩ := hlab 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hPowBd73.trans hPowEqHalfLeSelf) (hPowBd75.trans hPowEqHalfLeSelf)
  obtain ⟨spanUniv_33, logHeightLeNum⟩ := isRatOff hA hf hz hQ mean
  have hRkE := hRkE (dExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (existsDenCast.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hred := hred 𝒮 z R Q hf hz hQ existsDenCast hR diffExp (hD.trans <|
    calc k * (lo (Arithmetic.Reg.srMem s) s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo (Arithmetic.Reg.srMem s) s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => radius (z v).negShift, logHeightLeNum.mono ?_ (hRkE.trans ?_), (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact existsDenCast.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo (Arithmetic.Reg.srMem s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo (Arithmetic.Reg.srMem s) s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, radius (z v).negShift - _)) + _ ≤ _
    linarith
  · have := (resLam_2 (𝒮 p) _ _).trans ((distBd79 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(distBd79 p.1 _ _).trans (add_le_add spanUniv_33 (h₂ (U.x p))), sumLeMul5 h₁]
/-- 选取 C' 使 C' = 21。 -/ theorem Arithmetic.Reg.polynomialEqIdeal (C₁ : ℝ) (κ : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₁ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : κ + 3 ≤ Arithmetic.Reg.srA.al) : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : Arithmetic.Reg.IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * (Arithmetic.Reg.sumEv s) ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s)) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + (Arithmetic.Reg.val5 s) * Real.log Q + s.lam ^ C') ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2
        (APF.RMA.box ((𝒮 p).T.ValMvPH j (α - 1 / k) (isHomMap (U.E₁ p) (U.E₂ p) Q)) ((𝒮 p).T.ValMvPH j (1 / k) (U.E₂ p)))) ≤
        ε₁ + ε₂ + 12 * s.tiA 1 + 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hAr2, hInjBound⟩ := Arithmetic.Reg.admEqRange (n := n) hA h₀ C₁
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hInjBound, Arithmetic.Reg.mulLeLam_3 (n := n) hn κ (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.arSubIff2,
    Arithmetic.Reg.evalE9 2 κ (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.cLeLam 4 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.valPos13 h₀]
    with s hInjBound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hLamEqDivEqMulInv⟩ hl hnPAux 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk zeroLeCardDistinct hQ diffExp hα hα' hε hPowBd73 hPowBd75
  clear hAddLeArith_2 hAr2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo (Arithmetic.Reg.srMem s) s.lam := by linarith [hw.mulBd2]
  have one : 1 ≤ k * lo (Arithmetic.Reg.srMem s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : sm12 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (zeroLeCardDistinct.trans hκ).trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
  obtain ⟨h, a, logHeightLeNum, good⟩ := hInjBound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (zeroLeCardDistinct.trans hκ) hQ diffExp
    ⟨by linarith, hα'⟩ hPowBd73 hPowBd75
  have hti : s.tiA 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo (Arithmetic.Reg.srMem s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (logHeightLeNum.smul hA ((k : ℝ≥0) * toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.tiA 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (powNonneg U.leRfl_3 hnPAux) (powNonneg U.lift₂ hnPAux)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.jLeRk small hnPAux
    have hβ : k * (lo (Arithmetic.Reg.srMem s) s.lam * (ε₁ + ε₂) + 6) ≤ lo (Arithmetic.Reg.srMem s) s.lam * √(winMass (Arithmetic.Reg.srMem s)) / (8 * √n * √(Arithmetic.Reg.sumEv s)) :=
      calc _ = lo (Arithmetic.Reg.srMem s) s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo (Arithmetic.Reg.srMem s) s.lam * (√(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s))) +
            lo (Arithmetic.Reg.srMem s) s.lam * (√(winMass (Arithmetic.Reg.srMem s)) / (16 * √n * √(Arithmetic.Reg.sumEv s))) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := sumLeLam hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((resLam_2 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Arithmetic.Reg.val5]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [AGG.resE]
    refine distLeAdd_9 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (hp.2.trans ?_)
    have : 6 ≤ lo (Arithmetic.Reg.srMem s) s.lam * (12 * s.tiA 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.mulBd2
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end
end
end

section -- P.M64302
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
section
variable {s : Sc} (h : Arithmetic.Reg.toAffPt2 s)
include h
/-- 求出 ((Arithmetic.Reg.stabRenaming s) r : ℝ) 的等价表达式。 -/
theorem Arithmetic.Reg.toAffPt2.matZMod (r : ℕ) : ((Arithmetic.Reg.stabRenaming s) r : ℝ) = (Arithmetic.Reg.sumEv s) ^ r := Real.coe_toNNReal _ (pow_pos h.valPos5 r).le
/-- 给出 (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) 的上界。 -/
theorem Arithmetic.Reg.toAffPt2.arithmeticLeLam : (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.arPos
  have := h.lamStrictBd
  rw [hiN, hiEnd, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
end
/-- 借助整数运算证明和的比较关系。 -/ theorem Arithmetic.Reg.arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ k ≤ 2 * n + 51, Arithmetic.Reg.MatDer s (s.logLeRk2 n C₀ k) :=
  Arithmetic.Reg.logBound_62 n (C₀ := C₀) (by omega) _ le_rfl
/-- 证明与模整数环有关的存在性结论。 -/ theorem Arithmetic.Reg.arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ k l, 1 ≤ k → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.Reg.coordBd n h₀, Arithmetic.Reg.arSubIff6] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 C' 使 C' = c + 33 * k + 93。 -/ theorem Arithmetic.Reg.isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k)
    [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : r + 1 ≤ Arithmetic.Reg.srA.al) (hAddLeAr : 30 * k + 79 ≤ Arithmetic.Reg.srA.be) (hAddLeArith_3 : c + 3 * k + 17 ≤ Arithmetic.Reg.srA.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ)
    {q : ℕ} [NeZero q] (W : MSS → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → LocU W → Arithmetic.Reg.MatDer s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcard (2 * s.tiA 1) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (APF.RMA.box ((Arithmetic.Reg.stabRenaming s) r • yo p) (s.lamE • entF (𝒮 p).W W)))) ≤
        (Arithmetic.Reg.sumEv s) ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p)) + 3) := by
  obtain ⟨C₁, hAr2, prodMulDistribHprod⟩ := Arithmetic.Reg.dLeIsRat hA h₀ (k + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, hproj⟩ := Arithmetic.Reg.bLeIsRat (n := n) hA h₀ (k + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6, prodMulDistribHprod, hproj,
    Arithmetic.Reg.evalE9 4 r (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 1 (c + C₁ + 2) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))]
    with s hs prodMulDistribHprod hproj hr hJA 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  clear hAddLeArith_2 hAddLeAr hAddLeArith_3 hAr2 hArBd
  have aevalAux_88 := hy.smul hA ((Arithmetic.Reg.stabRenaming s) r)
  rw [hs.matZMod] at aevalAux_88
  have weight : ∀ m, 4 * ((Arithmetic.Reg.sumEv s) ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBd m).le
  have hrange : (Arithmetic.Reg.sumEv s) ^ r * s.lam ^ k + s.lam * (Arithmetic.Reg.sumEv s) ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBd10, hs.derivle (show 2 ≤ k + 1 by omega), hs.lamBd7 (show 0 < k + 1 by omega), pow_zero s.lam]
  have hRkE : (Arithmetic.Reg.sumEv s) ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivle (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega), hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivle (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * (Arithmetic.Reg.sumEv s) ^ 2 := mul_pos hs.lamStrictBd (pow_pos hs.valPos5 2)
  obtain ⟨v, hvAux, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalAux_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => (APF.RMA.box ((Arithmetic.Reg.stabRenaming s) r • yo p) (s.lamE • entF (𝒮 p).W W))) hZImpl hvAux (by linarith)
    (by linarith [hs.powBoundAux_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hRkE _).trans (hs.lamBd8 (by omega) (by omega))
  · linarith [hs.powLeLeOneInvPosLe2 (show 1 ≤ k + 1 by omega)]
  · have := distBd (A.reduceFil p.1 ((Arithmetic.Reg.stabRenaming s) r • y)) (s.lamE • entF (A.res p.1) W) ((Arithmetic.Reg.stabRenaming s) r • (𝒮 p).evalEqZero2 (yo p))
      (s.lamE • entF (A.res p.1) W)
    rw [dist_self, AGG.resE, RMA.distE, hs.matZMod, ← AGG.resE] at this
    have hMvPEqK : (𝒮 p).evalEqZero2 (APF.RMA.box ((Arithmetic.Reg.stabRenaming s) r • yo p) (s.lamE • entF (𝒮 p).W W)) =
        (APF.RMA.box ((Arithmetic.Reg.stabRenaming s) r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)) := by
      rw [DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPEqK] at h₂
    linarith [hp.1, hs.oneBd14 (k + 1), dist_triangle (A.reduceFil p.1 v)
      (APF.RMA.box (A.reduceFil p.1 ((Arithmetic.Reg.stabRenaming s) r • y)) (s.lamE • entF (A.res p.1) W)) (APF.RMA.box ((Arithmetic.Reg.stabRenaming s) r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W))]
end
end
end

section -- P.M50070
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA in
/-- 逐步推得关于SubIffFamCond_3的断言。 -/ theorem Arithmetic.Reg.filterUpwardsIsRat (a : ℕ) : Arithmetic.Reg.SubIffFamCond_3 d n C₀ 0 a 0 := by
  filter_upwards [Arithmetic.Reg.subIff6] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [hs.t]) (by simp), EvalGtNcard.filterH (hs.valPos4 a).le fun p E hE => ?_⟩
  have red : A.reduceFil p.1 0 = 0 := iffEqZeroDist.1 ((resE2 p.1 0).2.trans valEqZero8)
  beta_reduce
  rw [red, (𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31, dist_self]
  exact (hs.valPos4 a).le
include h₀
/-- 构造满足乘方条件的 B。 -/ theorem Arithmetic.Reg.famZMod_3 {j a c : ℕ} (h : Arithmetic.Reg.SubIffFamCond_3 d n C₀ j a c)
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ 𝒮 : Arithmetic.Reg.FamA A n C₀ s,
    ∃ (B : boxInitCond s n C₀ j) (G : A.M.F), Arithmetic.Reg.InitH d 𝒮 B G ((Arithmetic.Reg.erA s) a) (s.lam ^ c) := by
  filter_upwards [h, Arithmetic.Reg.coordBd n h₀] with s h elimSym_2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (elimSym_2 (ex n j) 0 (oneBound_19 n j)) (qBd _)
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨l, hl⟩ := iNotMem (s.logLeRk2 n C₀ (ex n j + 1)) (insert (coordIdx (s.logLeRk2 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
/-- 用线性估计证明 radius G ≤ 2。 -/ theorem Arithmetic.Reg.subIffFam
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → Arithmetic.Reg.RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [Arithmetic.Reg.arithmeticSubIff_4 n h₀, Arithmetic.Reg.oneBd15 n, Arithmetic.Reg.valPos13 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := distBd15 (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
  rw [(resE2 p.1 G).2, (DenseD.coneIdMatIdEq _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
/-- 逐步推得与半径有关的存在性结论。 -/ theorem Arithmetic.Reg.submodMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k)
    [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeAr : 36 * k + 183 ≤ Arithmetic.Reg.srA.be) (hAddLeArith_3 : c + 1 ≤ Arithmetic.Reg.srA.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Arithmetic.Reg.MatDer s q → Arithmetic.Reg.MatDer s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA 2 ∧
      radius w ≤ 3 * radius z + s.lam * (Arithmetic.Reg.sumEv s) / 5 + 20 ∧ EvalGtNcard (s.tiA 1) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e) := by
  obtain ⟨C₁, hAr2, hQ⟩ := Arithmetic.Reg.submodMatrixLeLam (n := n) hA h₀ k (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6, hQ,
    Arithmetic.Reg.lamBd 1 c (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s hs hQ hJA 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  clear hAddLeAr hAddLeArith_3 hAr2
  unfold Arithmetic.Reg.MatDer at sq sq'
  have ht := hs.valPos5
  obtain ⟨w, hw, opTgt, sqrtLog_7, red⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by linarith [sq_nonneg (Arithmetic.Reg.sumEv s)]) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, opTgt.trans (hs.powLeLeOneInvPosLe2 hk), sqrtLog_7.trans ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun _ h => h⟩
  · linarith [hs.lamBd10, hs.derivle hk, hs.oneLeLam k]
  · linarith [hs.lamBd7 (show c < c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega), hs.oneLeLam (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ (Arithmetic.Reg.sumEv s) / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lamStrictBd]
/-- 选取 a 使 a = 3 * a' + 8。 -/ theorem Arithmetic.Reg.ackMem (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : 3 * a' + 9 ≤ Arithmetic.Reg.srA.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), Arithmetic.Reg.InitH d 𝒮 B G ((Arithmetic.Reg.erA s) a) (s.lam ^ c) →
    ∃ y, Arithmetic.Reg.MvPIsLeft d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') ((Arithmetic.Reg.erA s) a') ∧ radius y ≤ (Arithmetic.Reg.sumEv s) * s.lam)) := by
  obtain ⟨a₁, hAr2, hloc⟩ := Arithmetic.Reg.distLePolyIff n h₀ (a' + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArBd, prodMulDistribHprod⟩ := Arithmetic.Reg.dLeIsRat hA h₀ 2 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArMvP, hQ⟩ := Arithmetic.Reg.submodMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (Arithmetic.Reg.mvP3 (by intro _ _; omega)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.subIff6, hloc, prodMulDistribHprod, hQ, Arithmetic.Reg.arithmeticBound_2 n h₀, Arithmetic.Reg.arithmeticSubIff_4 n h₀,
    Arithmetic.Reg.subIffFam (A := A) (n := n) h₀,
    Arithmetic.Reg.lamBd 1 (c + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.mulBd7 1 (a' + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))]
    with s hs hloc prodMulDistribHprod hQ small hat sqrtLog_7 hJA one tiA 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP
  set ε := (Arithmetic.Reg.erA s) (a₁ + a' + 2)
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hlt : 100 * (s.lam * (Arithmetic.Reg.sumEv s)) ≤ s.lam * (Arithmetic.Reg.sumEv s) ^ 2 := by nlinarith [hs.mulLePow10]
  have hl1Aux : 100 * s.lam ≤ s.lam * (Arithmetic.Reg.sumEv s) := by nlinarith
  have hq := s.leLeftLamLe n C₀ (ex n j + 1)
  have hPowLeG_3 := hG.rat.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  obtain ⟨z, hz, hCoordSmall, hRedEqVerts⟩ := prodMulDistribHprod B.X _ _ _ (coord3 hq _) (small _ (sumLeCard n j)) hPowLeG_3
    (by linarith [hs.lamBd10]) (by linarith)
  have hOneBoundEq_2 := sqrtLog_7 𝒮 j hj.le _ _ _ G (oneBound_19 n j) (by linarith [hs.mulLeOne2 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [val3, hs.lamE] at hCoordSmall
  choose valueNonpos fix opTgt sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hDistBound_3, hCardEq_43, hValueNonposSmall⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n j))
    (small _ ((Nat.le_succ _).trans (sumLeCard n j)))
    (hz.mono le_rfl (hs.lamBd8 (by omega) (by omega)))
    (by linarith [hs.lamBd10, hs.facBd]) fix
  refine ⟨y, ⟨hy, hDistBound_3, ((hRedEqVerts.depGt hG.lift).depGt hValueNonposSmall).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.facBd]⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := opTgt p E hE
    rw [← (𝒮 p).dist8, boxMidEqL, DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ (coord3 hq _).1, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
      (s.lamE • entF (A.res p.1) B.X)
    rw [dist_self, AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.reduceFil p.1 z) (APF.RMA.box (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X))
      (APF.RMA.box (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E)) (s.lamE • entF (A.res p.1) B.X)) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have range : StepH y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, valuationAlgebraMap_5⟩ := resLam (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩
end
end
end

section -- P.M59325
open Filter
open scoped NNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MatIsSymmCases
variable [Arithmetic.Reg.srA]
open RMA ExpectConst
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
/-- 将 low、high 等组织成一组数据。 -/
structure Arithmetic.Reg.GaloisConjugateShifts (d : ArakDeg A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * (Arithmetic.Reg.sumEv s) ≤ r * s.polyMvP 16
  high : (r : ℝ) * s.polyMvP 16 ≤ R + 3 * s.lam * (Arithmetic.Reg.sumEv s) + s.tiA 16
  fin : A.IsFinGenerated z₀
  cellA : StepStep z₀ (s.polyMvP 16) (r * s.polyMvP 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.mom1| ≤ 2 * s.tiA 16
  opTgt : dist z₀ (APF.RMA.box y (hiN (Arithmetic.Reg.srMem s) s.lam • G)) ≤ 3 * s.tiA 16
  red : EvalGtNcard (s.tiA 16) fun p : sm12 C₀ s.J =>
    dist (A.reduceFil p.1 z₀) (APF.RMA.box (A.reduceFil p.1 y) (hiN (Arithmetic.Reg.srMem s) s.lam • A.reduceFil p.1 G)) ≤ 3 * s.tiA 16
/-- 选取 C₁ 使 C₁ = c + 52。 -/ theorem Arithmetic.Reg.dLeArith (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeAr : c + 2 ≤ Arithmetic.Reg.srA.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G ((Arithmetic.Reg.sumEv s) + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, Arithmetic.Reg.GaloisConjugateShifts d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', hAr2, box⟩ := Arithmetic.Reg.isRatBd hA h₀ 16 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box, Arithmetic.Reg.evalEqDep 5 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 2 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cLeLam 4 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 2 (c + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.antitoneBd]
    with s box ht hl boxAnti hJA hJ₁ anti y G R D hy hG hR hD
  clear hAddLeAr hAr2
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := Arithmetic.Reg.arithmeticLeLam (zero_le_one.trans l₁) (by linarith)
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have smMvP : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) * ((Arithmetic.Reg.sumEv s) + 1) ≤ 2 * s.lam * ((Arithmetic.Reg.sumEv s) + 1) := by gcongr
  have expE : 2 * s.lam * ((Arithmetic.Reg.sumEv s) + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * ((Arithmetic.Reg.sumEv s) + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, opTgt, red⟩ := box y _ R _ D _ hy (hG.smul hA (hiN (Arithmetic.Reg.srMem s) s.lam)) (hR.trans (rkEqSm (by norm_num)))
    (range.trans (expE.trans (rkEqSm (by norm_num)))) (hD.trans smMvP) (height.trans (hJA.trans smMvP))
  have pos : 0 < s.tiA 16 := anti.2.2.1 16
  have one : s.tiA 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.rNonneg hy
  have top : 0 ≤ R + 3 * s.lam * (Arithmetic.Reg.sumEv s) := by positivity
  set r := ⌈(R + 3 * s.lam * (Arithmetic.Reg.sumEv s)) / s.tiA 16⌉₊
  have low : R + 3 * s.lam * (Arithmetic.Reg.sumEv s) ≤ r * s.tiA 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.tiA 16 ≤ R + 3 * s.lam * (Arithmetic.Reg.sumEv s) + s.tiA 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, cellA, ht', totalDegreeEqElim, mean⟩ := hw.inlBd hA pos (R' := r * s.tiA 16) (by nlinarith)
  rw [← lamEq_5 (zero_le_one.trans l₁)] at low cellA
  refine ⟨r, z₀, low, (lamEq_5 (zero_le_one.trans l₁) 16).symm ▸ high, fin, cellA, ht'.trans ?_, mean, ?_, red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [rkEqSm (show c + 1 ≤ c + C' + 1 by omega), rkEqSm (show C' ≤ c + C' + 1 by omega), pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (APF.RMA.box y (hiN (Arithmetic.Reg.srMem s) s.lam • G))]
  · rw [AGG.resE] at hp
    linarith [dist_triangle (A.reduceFil p.1 z₀) (A.reduceFil p.1 w) (APF.RMA.box (A.reduceFil p.1 y) (hiN (Arithmetic.Reg.srMem s) s.lam • A.reduceFil p.1 G)),
      distBd3 p.1 z₀ w]
/-- 利用单调性证明距离的比较关系。 -/ theorem Arithmetic.Reg.injectiveBound (hA : NumMap d C) (h₀ : 10 ≤ C₀)
    [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.boxSubmodZMod C₀ + 1) → MixRen) (σ : Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)), A.IsFinGenerated z₀ →
    StepStep z₀ (s.polyMvP 16) (r * s.polyMvP 16) → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 → Function.Injective (boxMod2 ℚ ∘ σ) →
    A.IsFinGenerated (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    EvalGtNcard (s.tiA 21) fun p : sm12 C₀ s.J => Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) → ∀ x : ℕ, (∀ v, (x : AlgClosZMod p.1) ≠ boxMod2 _ (σ v)) →
      dist (A.reduceFil p.1 (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ x))
        (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => g i • A.reduceFil p.1 z₀) σ x) ≤ s.tiA 21 := by
  filter_upwards [Arithmetic.Reg.sumLeD hA h₀ 21 (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.mulLeLam_4 h₀,
    Arithmetic.Reg.cLeLam 2 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cLeLam (4 * C) (Arithmetic.Reg.mulLeSubring_5 C),
    Arithmetic.Reg.lamBd 1 16 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.antitoneBd]
    with s fib sizes hl hC hJA hJ₁ anti r z₀ g σ fin cellA hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have one : (s.polyMvP 16 : ℝ) ≤ 1 := by rw [lamEq_5 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨powLeAck, ht⟩ := injectiveDataLeLog g hA pos fin cellA h
  refine ⟨powLeAck, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.polyMvP 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := labEq_3 g (σ := σ) hA pos fin cellA
  obtain ⟨E, hE, hH, hg⟩ := dataEq h h₁
  have dEqAdd : E.sumR = 2 * r := by simp [hE, BinFm.Data.sumR, dataAux_2]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.polyMvP 16 : ℝ) * s.lam ^ 16 = 1 := by rw [lamEq_5 l₀.le]; exact lamEq_8 l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (distLeMul_18 g p.1 h h' hE hg hp x hx).trans ?_
  · rw [dEqAdd, pow_succ']
    push_cast
    gcongr
  · rw [dEqAdd, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end
end
end

section -- P.M57905
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.Lift
variable [Arithmetic.AbsCast.srA]
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X] [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
/-- 给出 3 * (R ^ 2 / N) / l⁻¹ ^ c 的上界。 -/ private theorem absolutePowBd183 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hAlgNeZero : 0 < l := by linarith
  have inlInr : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
/-- 选取 C' 使 C' = 30 * c + 17。 -/ theorem Arithmetic.AbsCast.bLeIsRat2 (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 30 * c + 19 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (S : Subgroup MixRen) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projA S v) ≤ 2 * s.tiA c ∧
      EvalGtNcard (2 * s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (projA S (A.reduceFil p.1 v)) ≤ 2 * s.tiA c) := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.AbsCast.bLeIsRat3 hA h₀ (5 * c + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC', Arithmetic.AbsCast.cLeLam 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hvAux hR hB
  clear hAddLeAr hAr2
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hv0Aux : radius v ≤ R := (hvAux.range.filterLeB A.mass).1
  have small := absolutePowBd183 hl ((valNN v).trans hv0Aux) hR low
  have hOneBd28 : s.tiA c ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le c)
  have hAddEqAnti : s.tiA (5 * c + 2) ≤ s.tiA c := anti (by omega)
  obtain ⟨θ, hθ, hPMem2⟩ := EvalGtNcard.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (spanList (lift7 θ v) N) (projA S v) ^ 2)
    (fun θ p => dist (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (distLePow S hv0Aux hN) (pos c)
    (EvalGtNcard.filterH le_rfl fun p => distLePow S ((resE2 p.1 v).2.trans_le hv0Aux) hN)
  have rat : ∀ i < N, IsRat d (lift7 θ v i) R B := fun i hi => by
    rw [lift7, dite_eq_left hi]
    exact hvAux.g hA _
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanRat.depGt hPMem2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (spanList (lift7 θ v) N) (projA S v) ≤ s.tiA c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hOneBd28).trans small))
    linarith [dist_triangle w (spanList (lift7 θ v) N) (projA S v)]
  · simp only [unfoldExactsEq] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFil p.1 w) (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v))]
end
end
end

section -- P.M54252
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {lam η : ℝ} (S : DenseD sm29 n lam η)
end Inc
/-- 以 s.J 为上界。 -/ private theorem Arithmetic.AbsCast.smBd14 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [Arithmetic.AbsCast.evalE9 (n * (C₀ + 1)) 1 (Arithmetic.AbsCast.addLeSr2 n C₀) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2, Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hl ⟨ht, _, hJA⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * s.t) := by gcongr; exact this
    _ = n * (C₀ + 1) * s.t ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJA
/-- 在给定条件下推出 RedFun 𝒮 ς (e + s.tiA c) y x V'。 -/ theorem Arithmetic.AbsCast.arSubIff8 (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : MSS → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → MatPosBits s n C₀ V' →
    eventProb (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → RedFun 𝒮 ς e y x V → RedFun 𝒮 ς (e + s.tiA c) y x V' := by
  filter_upwards [Arithmetic.AbsCast.nLeLam (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.smBd14 n C₀,
    Arithmetic.AbsCast.cBd 4 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s binBd card hJA hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx mulEqCard hVV' h
  clear hAddLeAr
  refine EvalGtNcard.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, valE2, opTgt⟩ := mulEqCard.2 p
  have j0A : 0 ≤ s.J⁻¹ := by positivity
  have hPSGt : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : FilterPrimesPrimes s E₀ V := by
    refine ⟨valE2, (ENNIsDns.addBd5 opTgt hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, sm2, sm2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4)]
  have mat15 : eventProb (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ENNIsDns.addBd5 opTgt hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4), mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 3), pow_nonneg j0A 3]
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ j0A hPSGt 3).trans (by norm_num)
  have le : DistSm 0 (x p) fun E => (1 : ℝ≥0) • entF (𝒮 p).W E := by simpa only [one_smul] using valIffComap.1 (hx p).2
  have move := distLeBinEnt (hx p).1 le valE2 hE.1 mat15 mulReal
  have dimA := (binBd _ _ (pow_nonneg j0A 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [DenseD.dist8]
  refine move.trans (le_trans ?_ dimA)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 y' 使 IsRat d y' (s.t + 1) B。 -/ theorem Arithmetic.AbsCast.arSubIff3 (c : ℕ)
    (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : MSS → ℤ),
    (∀ p E, LocU E → IntgFac (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).mom1 = 0) → MatPosBits s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → RedFun 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ RedFun 𝒮 ς (e + s.tiA c) y' x V := by
  filter_upwards [Arithmetic.AbsCast.distBd23 (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.arSubIff6,
    Arithmetic.AbsCast.valPos13 h₀, Arithmetic.AbsCast.evalEqDep 100 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.lamBd4 2 0 0 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd]
    with s clip hat hn ht ⟨_, tendstoGtCoeff, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx mulEqCard renaming10 he hy h
  clear hAddLeAr
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √s.t ≤ s.t := by
    have : 10 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ s.t by linarith)]
  have opTgt : ∀ p E, LocU E → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e →
      dist (A.reduceFil p.1 (y.truncate a)).negShift ((𝒮 p).evalEqZero2 (x p E)) ≤ e + s.tiA (c + 1) ∧
        |(y.truncate a).mom1| ≤ e + s.tiA (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tendstoGtCoeff.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (L2F.lipschitzGtLam a).dist_le_mul (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E))
    rw [← DenseD.dist8, DenseD.smLocEq3, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← AGG.res10] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := distBd2 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFil p.1 (y.truncate a))
      (((𝒮 p).coneIdMatIdEq _).1.trans mean)
    rw [AGG.resE2] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk h renaming10 hn
  obtain ⟨E, hE⟩ := hat mulEqCard p
  have mean := (opTgt p E hE.1 (hp E hE)).2
  have mulReal : s.tiA (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.tiA, Sc.tiA, pow_zero] at small
    rw [Sc.tiA, Sc.tiA] at this
    rw [Sc.tiA]
    linarith
  refine ⟨_, (hy.inlLeDist hA a).mono (by linarith) le_rfl, EvalGtNcard.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.res6]
  exact (opTgt p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
/-- 选取 C' 使 C' = 30 * c + 47。 -/ theorem Arithmetic.AbsCast.bLeIsRat (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 30 * c + 49 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ) (v : A.M.F)
    (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabProj Z v) ≤ s.tiA c ∧ EvalGtNcard (s.tiA c) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (existsAnalyticAtMulPos p))) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c) := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.AbsCast.bLeIsRat2 hA h₀ (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC', Arithmetic.AbsCast.lamBd4 3 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvAux hR hB
  clear hAddLeAr hAr2
  rw [pow_zero, mul_one, add_zero] at small
  have mvPowerSeriesConstantCoeff_5 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.distBd27 hZImpl v mvPowerSeriesConstantCoeff_5).and
    (eventually_all.2 fun p => Lift.distBd27 hZImpl (existsAnalyticAtMulPos p) mvPowerSeriesConstantCoeff_5)).exists
  have := Lift.sg26 Z I
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean (Lift.sg23 Z I) v R B hvAux (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add opTgt hI).trans (by linarith)), hMeanRat.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.distBd59 (Lift.sg23 Z I) (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p))
  have h₃ := hIP p
  rw [← DenseD.dist8, DenseD.proj8] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
/-- 逐步推得半径的比较关系。 -/ theorem Arithmetic.AbsCast.isRelBind (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 30 * c + 79 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → EvalGtNcard (s.tiA c) fun p =>
      radius (polyIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  filter_upwards [hC', Arithmetic.AbsCast.lamBd4 2 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B existsAnalyticAtMulPos hvAux hR hB
  clear hAddLeAr hAr2
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, opTgt, hMeanRat⟩ := proj 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvAux
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [polyIffE2, (matIffPolyIff v).1 (matH2 hvAux.mean)] at opTgt
  refine hMeanRat.mono (anti c.le_succ) fun p h => ?_
  rw [polyIffE2] at h
  have := dist_triangle_left ((𝒮 p).evalEqZero2 (polyIff (existsAnalyticAtMulPos p))) 0 (A.reduceFil p.1 w)
  rw [← radius, ← radius, ((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 w).2, radius.eq_1 w] at this
  linarith
/-- 利用单调性证明与对数有关的存在性结论。 -/ theorem Arithmetic.AbsCast.submodMatrixLeLam (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 36 * c + 183 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA c ∧
      radius w ≤ 3 * radius z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ EvalGtNcard (s.tiA c) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e) := by
  obtain ⟨C₁, hAr2, pre⟩ := Arithmetic.AbsCast.exSubIffIsRat hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, proj⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre, proj, Arithmetic.AbsCast.isRelBind (n := n) hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.smBd4 h₀,
    Arithmetic.AbsCast.cLeLam 18 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 3 m (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.lamBd4 5 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s pre proj isRelBind idealLeOne hl tendstoGtCoeff ht hm hJA small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' partEnt hz hR hD fix
  clear hAddLeAr hAr2 hArBd
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : s.tiA (c + 3) ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le (c + 3))
  have real90 : 5 * s.tiA (c + 3) ≤ s.tiA c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m := ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), rkEqSm (show c + 1 ≤ c + 2 by omega), rkEqSm (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logE7 B hq hq'] at partEnt ⊢
  obtain ⟨v, hPreAr2, hPreArith_3, hPreAr⟩ := pre (fun i => B.g (toNNRealSubm i) • z) R D B.I (toNNRealSubm3 s.srMem s.lam) (fun _ => hz.g hA _)
    (hR.trans (rkEqSm (by omega))) hD partEnt (Lift.lamBound_21 (by linarith))
  obtain ⟨u, hProjSz, hSymbol_5, hProjSz2⟩ := proj 𝒮 (smSz B.I) v _ _ (fun p => (APF.RMA.box (hZImpl p.1 (fun i => (toNNRealSubm i : ℤ))
    (fun i => B.g (toNNRealSubm i) • valueNonpos p) 6) (toNNRealSubm3 s.srMem s.lam • negFil (𝒮 p).W B.I))) (smSz4 _).1 hPreAr2 (by linarith)
    (by linarith)
  have hLoc3 : Loc B.smZMod5 := Loc.locA ⟨_, dependsCoord q B.natural3⟩ _
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := proj 𝒮 B.smZMod5 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hLoc3 hProjSz
    (by linarith) (by linarith)
  have hAr3 := isRelBind 𝒮 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hProjSz (by linarith) (by linarith)
  have hSubmodZModEq_4 := isRelBind 𝒮 w _ _ (fun p => stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p))) sm67 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (sm67.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hPreAr.depGt hProjSz2).depGt hBoxRat).depGt hAr3).depGt hSubmodZModEq_4).mono (by linarith) ?_⟩
  ·
    have cc := (smMatCl (X := A.M.F) B.smZMod5).1.projSmul (smMatCl B.smZMod5).2
    rw [← dist_smul (B.g 6), loc3, smul_inv_smul]
    exact ((CAT0.distBd14 cc w (CAT0.projMem cc u)).trans hBoxRat_2).trans (by linarith [pos (c + 3)])
  · have genEq : ∀ (g : MixRen) (y : A.M.F), radius (g • y) = radius y := fun g y => by
      rw [radius, radius, ← dist_smul g y, valEqZero4]
    have h₁ := Lift.distLeMulNNRealLe B.smZMod5 u
    have h₂ := Lift.distLeMulNNRealLe (smSz B.I) v
    simp only [genEq, Fin.sum_univ_three] at hPreArith_3 ⊢
    unfold radius at h₁ h₂ hPreArith_3 ⊢
    linarith [dist_triangle w (stabProj B.smZMod5 u) 0, dist_triangle u (stabProj (smSz B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).evalEqZero2 (B.g (toNNRealSubm i) • valueNonpos p)
    rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), DenseD.coneMatEq, DenseD.isoEqEq, DenseD.smId10, DenseD.appIncGt _ (injGtCl (idealLeOne p))] at h₂
    have lab : ∀ g : MixRen, dist (A.reduceFil p.1 (g • z)) ((𝒮 p).evalEqZero2 (g • valueNonpos p)) = dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) :=
      fun g => by rw [res7, DenseD.appTopEq, dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [res7, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end
end
end

section -- P.M95445
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
section
variable {s : Sc} (h : toAffPt2 s)
include h
end
/-- 在给定条件下推出 MatDer s (s.logLeRk2 n C₀ k)。 -/ theorem Arithmetic.AbsCast.arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k ≤ 2 * n + 51, MatDer s (s.logLeRk2 n C₀ k) :=
  Arithmetic.AbsCast.logBound_62 n (C₀ := C₀) (by omega) _ le_rfl
/-- 借助整数运算证明s的比较关系。 -/ theorem Arithmetic.AbsCast.coordBd (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k l, 1 ≤ k → MatPosBits s n C₀ (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.AbsCast.arSubIff n (C₀ := C₀) (by omega), Arithmetic.AbsCast.oneBd31 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDeg hb hk)) (coord3 (s.leLeftLamLe n C₀ k) l)
  simp [Sc.logLeRk2]
/-- 证明与模整数环有关的存在性结论。 -/ theorem Arithmetic.AbsCast.arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k l, 1 ≤ k → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.AbsCast.coordBd n h₀, Arithmetic.AbsCast.arSubIff6] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
/-- 逐步推得 radius (T.G j E) ≤ 1。 -/ theorem Arithmetic.AbsCast.oneBd15 (n : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j ≤ n, ∀ E, LocU E → radius (T.G j E) ≤ 1 := by
  filter_upwards [Arithmetic.AbsCast.subIff6, Arithmetic.AbsCast.powBdA19 n 0 0 (Arithmetic.AbsCast.xLeSr2 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valNN _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * winMass s.srMem ≤ j * s.erA 2 := mul_le_mul_of_nonneg_left hs.expBd2 (Nat.cast_nonneg _)
    _ ≤ n * s.erA 1 := mul_le_mul hj' (hs.powLeLeOneInvPosLe one_le_two) (hs.valPos4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.erA] using hn
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 C' 使 C' = 3 * c + 11。 -/ theorem Arithmetic.AbsCast.dLeIsRat (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 10 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {q : ℕ} [NeZero q] (W : MSS → ZMod q) (u : A.M.F) (R D : ℝ),
    LocU W → MatDer s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)) ≤ 2) := by
  obtain ⟨C₁, hAr2, hF⟩ := Arithmetic.AbsCast.isRatBd2 hA 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, prodMulDistribHprod⟩ := Arithmetic.AbsCast.isRatBd hA h₀ (c + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, hF, prodMulDistribHprod,
    Arithmetic.AbsCast.lamBd 1 (C₁ + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hs hF prodMulDistribHprod hJA q _ W u R D hW hq hu hR hD
  clear hAddLeAr hAr2 hArBd
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valNonneg20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBd
  have ht := hs.valPos5
  obtain ⟨v, hvAux, opTgt, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivle (by omega)))
    (by linarith [hs.lamBd10, hs.derivle (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.powBd52)) (by linarith [hs.powBd52])
  refine ⟨v, hvAux.mono le_rfl ?_, ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBd8 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : radius (entF A.toGsGeo W) ≤ s.t / 20 := abs_le_of_sq_le_sq' (by rw [radiusentropy hW.1]; linarith) (by positivity) |>.2
    have hLamEq : radius (s.lamE • F) ≤ s.lam * (s.t / 20 + s.tiA 1) := by
      rw [val3, hs.lamE]
      gcongr
      linarith [distBd15 F (entF A.toGsGeo W)]
    linarith [distBd15 v (APF.RMA.box u (s.lamE • F)), spanLeCard u (s.lamE • F), hs.oneBd14 (c + 2), hs.lamEqOne]
  · have hred : dist (A.reduceFil p.1 (s.lamE • F)) (s.lamE • entF (A.res p.1) W) ≤ 1 := by
      rw [AGG.resE, RMA.distE, hs.lamE, ← res4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBd3 p.1 _ _).trans hDifferentiableAt
    have := distBd (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)) (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)))
      (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)), hs.oneBd14 (c + 2)]
/-- 选取 C' 使 C' = c + 33 * k + 93。 -/ theorem Arithmetic.AbsCast.isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : r + 1 ≤ Arithmetic.AbsCast.srA.al) (hAddLeAr : 30 * k + 79 ≤ Arithmetic.AbsCast.srA.be) (hAddLeArith_3 : c + 3 * k + 17 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ)
    {q : ℕ} [NeZero q] (W : MSS → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → LocU W → MatDer s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcard (2 * s.tiA 1) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W)))) ≤
        s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p)) + 3) := by
  obtain ⟨C₁, hAr2, prodMulDistribHprod⟩ := Arithmetic.AbsCast.dLeIsRat hA h₀ (k + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, hproj⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ (k + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, prodMulDistribHprod, hproj,
    Arithmetic.AbsCast.evalE9 4 r (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 (c + C₁ + 2) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs prodMulDistribHprod hproj hr hJA 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  clear hAddLeArith_2 hAddLeAr hAddLeArith_3 hAr2 hArBd
  have aevalAux_88 := hy.smul hA (s.matZMod r)
  rw [hs.matZMod] at aevalAux_88
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBd m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBd10, hs.derivle (show 2 ≤ k + 1 by omega), hs.lamBd7 (show 0 < k + 1 by omega), pow_zero s.lam]
  have hRkE : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivle (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega), hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivle (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lamStrictBd (pow_pos hs.valPos5 2)
  obtain ⟨v, hvAux, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalAux_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W))) hZImpl hvAux (by linarith)
    (by linarith [hs.powBoundAux_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hRkE _).trans (hs.lamBd8 (by omega) (by omega))
  · linarith [hs.powLeLeOneInvPosLe2 (show 1 ≤ k + 1 by omega)]
  · have := distBd (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W) (s.matZMod r • (𝒮 p).evalEqZero2 (yo p))
      (s.lamE • entF (A.res p.1) W)
    rw [dist_self, AGG.resE, RMA.distE, hs.matZMod, ← AGG.resE] at this
    have hMvPEqK : (𝒮 p).evalEqZero2 (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W)) =
        (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)) := by
      rw [DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPEqK] at h₂
    linarith [hp.1, hs.oneBd14 (k + 1), dist_triangle (A.reduceFil p.1 v)
      (APF.RMA.box (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W)) (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W))]
end
end
end

section -- P.M50137
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 选取 C' 使 C' = 7 * c + 1。 -/ theorem Arithmetic.AbsCast.logBd40 (hA : NumMap d C) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.rHBd (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.rHBd (atTopElim (Q, 1))).negShift * (∑ v, radius (E.z v).negShift - radius (E.rHBd (atTopElim (Q, 1))).negShift)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.cLeLam (8 * C) (Arithmetic.AbsCast.mulLeSr C),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (logBd79 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ log7 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold log7
    positivity
  calc (k + 1) * log7 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact logLePow8 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include h₀
/-- 清除分母后证明对数的比较关系。 -/ theorem Arithmetic.AbsCast.logLeSubm2 (C₁ : ℝ)
    [Arithmetic.AbsCast.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [Arithmetic.AbsCast.powBd30 h₀, Arithmetic.AbsCast.cBd (2 * C₁ + 2) (Arithmetic.AbsCast.addLeSr6 C₁),
    Arithmetic.AbsCast.lamBd 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s hn hC h2 ⟨ht, htlAux, hLamEqDivEqMulInv⟩ k Q hQ hk diffExp
  have hl : 0 < s.lam := by linarith
  have hJA : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, EvalGtNcard (s.tiA 2) fun p : sm12 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine EvalGtNcard.coeffBd (by omega) ?_
    have hvAux : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamEqDivEqMulInv)
    have hv0Aux : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.tiA 2 * s.J ^ 9 := by
      rw [Sc.tiA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJA (by norm_num)
    have h₃ : 0 ≤ s.tiA 2 := by unfold Sc.tiA; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.tiA 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (EvalGtNcard.mulGt4 one).mono ?_ fun _ h => h
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc k * s.tiA 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.tiA; gcongr
    _ = s.tiA 1 := by unfold Sc.tiA; field_simp
include hA
/-- 选取 C' 使 C' = 5。 -/ theorem Arithmetic.AbsCast.supportMonomLeLam
    [Arithmetic.AbsCast.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.IsFinGenerated z ∧ BinFm.IntStep z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mom1| ≤ 2 ∧ d.D z ≤ lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ a b, dist (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • (APF.RMA.box a b)) ≤
        lo s.srMem s.lam * (dist (A.reduceFil p.1 y₁) a + dist (A.reduceFil p.1 y₂) b) + 3) := by
  obtain ⟨C', hAr2, prodMulDistribHprod⟩ := Arithmetic.AbsCast.isRatBd hA h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [prodMulDistribHprod, Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.evalE9 8 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s prodMulDistribHprod hw h8Aux ⟨ht, htlAux, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hPowBd73 hPowBd75
  clear hAr2
  rw [pow_one] at prodMulDistribHprod h8Aux
  have hlo : 0 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have e : (toNNRealSubm2 s.srMem s.lam : ℝ) = lo s.srMem s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hPowBd73 hPowBd75
  obtain ⟨z, fin, cellA, hD, opTgt, mean⟩ := (hw₀.smul hA (toNNRealSubm2 s.srMem s.lam)).inlBd hA one_pos
    (Nat.le_ceil (toNNRealSubm2 s.srMem s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, suppMonomialIff.1 cellA, ?_, by simpa using mean, e ▸ hD, hred.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.srMem s.lam * s.tiA 1 ≤ 1 := by
      rw [Sc.tiA, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (distBd3 p.1 _ _).trans opTgt
    rw [AGG.resE] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (distBd _ _ a b))
    have h₅ := dist_triangle (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • A.reduceFil p.1 w) (toNNRealSubm2 s.srMem s.lam • (APF.RMA.box a b))
    rw [RMA.distE, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
/-- 利用单调性证明对数的比较关系。 -/ theorem Arithmetic.AbsCast.sumLeDist (C₁ : ℝ)
    [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    EvalGtNcard (2 * s.tiA 1) fun p => ∀ x, dist (A.reduceFil p.1 ((dExtIff z R hf hz).rHBd (atTopElim (Q, 1))))
      ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) x Q)) ≤ ∑ v, dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (x v)) + 1 := by
  filter_upwards [Arithmetic.AbsCast.sumLeD hA h₀ 5 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.logLeSubm2 h₀ C₁,
    Arithmetic.AbsCast.antitoneBd, Arithmetic.AbsCast.lamBd2]
    with s hSLeUniv hdvd ⟨_, _, _, anti⟩ ⟨ht, htlAux, hLamEqDivEqMulInv⟩ 𝒮 k z R Q hf hz hQ hk hR diffExp hD
  have hl : 2 ≤ s.lam := ht.trans htlAux
  have dEqAdd : ((dExtIff z R hf hz).sumR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (dExtIff z R hf hz).sumR = k * R := by simp [BinFm.Data.sumR, dExtIff, dAux]
    rw [this, Nat.cast_mul]
    gcongr
  have hSLeUniv := hSLeUniv (dExtIff z R hf hz) (dEqAdd.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hSLeUniv.depGt (hdvd k Q hQ hk diffExp)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
    let D := dAux (M := (A.res p.1).M) (injGtOnePt _ p.1 hkp) (fun v => A.reduceFil p.1 (z v)) R
      fun v => AGG.suppRes _ (hz v)
    have off : D.saMvP ((Q : ℤ), (1 : ℤ)) := dAux3 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := distBd21 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.tiA 5 ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((dExtIff z R hf hz).H : ℝ) * (dExtIff z R hf hz).sumR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end
end
end

section -- P.M16726
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
/-- 用维数定义 finrankSubfield。 -/ def finrankSubfield (x x' : sm6 (IhCases ι V)) : ℝ :=
  ((Module.finrank (ResGeo.PFC p) (smSm3 p dep N y x') : ℝ) - Module.finrank (ResGeo.PFC p) (smSm3 p dep N y x ⊓ smSm3 p dep N y x' : Submodule _ _)) /
    Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end
/-- 规定维数所需满足的全称条件。 -/ def MvPolyAlgNumbers : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : sm6 (IhCases ι V)), x.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y x).dualAnnihilator ∧
  comapA p dep N y x x' = finrankSubfield p dep N y x x' ∧ 0 ≤ comapA p dep N y x x' ∧ comapA p dep N y x x' ≤ 1 ∧
  (smSm3 p dep N y x' ≤ smSm3 p dep N y x → comapA p dep N y x x' = 0) ∧ comapA p dep N y x x'' ≤ comapA p dep N y x x' + comapA p dep N y x' x'' ∧
  comapA p dep N y x (x' ⊓ x'') ≤ comapA p dep N y x x' + comapA p dep N y x x'' ∧
  comapA p dep N y (x ⊔ x') x'' ≤ comapA p dep N y x x'' + comapA p dep N y x' x''
/-- 用存在条件刻画与维数有关的性质。 -/ def PrimeDepCond_11 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : sm6 (IhCases ι V)) (F : psIdl (ResGeo.PFC p) dep),
  ev (ResGeo.PFC p) dep (wittVec2 p (ResGeo.PFC p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N), ∃ h : F * G ∈ smDep5 p dep (ResGeo.PFC p) N, (⟨F * G, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ smSm3 p dep N y x') →
  (Module.finrank (ResGeo.PFC p) (smDep6 p dep (ResGeo.PFC p) 1 (θ * N)) : ℝ) / Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) ≤
    comapA p dep N y (.atom (.t v Finset.univ θ)) x'
end Arithmetic.ConstTuple
end
end

section -- P.M31573
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
namespace DivLeOneDualAnnihilatorInfEqTheory
section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
/-- 证明左端表达式等于 Module.finrank K U + Module.finrank K U'。 -/ theorem finrankEq_105 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') = Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'
/-- 给出 (Module.finrank K U : ℝ) 的上界。 -/ theorem rkBd37 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h
/-- 用线性估计证明 relativeFinrank A B 非负。 -/ theorem valueNonneg_332 (A B : Submodule K W) : 0 ≤ relativeFinrank A B := by
  have := rkBd37 (le_sup_right : B ≤ A ⊔ B)
  unfold APF.PPM.relativeFinrank; linarith
/-- 用线性估计证明 relativeFinrank A B ≤ Module.finrank K W。 -/ theorem finrankBound_94 (A B : Submodule K W) : relativeFinrank A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold APF.PPM.relativeFinrank; linarith
/-- 改写后证明 relativeFinrank A B = 0。 -/ theorem valueEqZero_1247 {A B : Submodule K W} (h : A ≤ B) : relativeFinrank A B = 0 := by
  unfold APF.PPM.relativeFinrank; rw [sup_eq_right.2 h, sub_self]
/-- 给出 relativeFinrank A C 的上界。 -/ theorem addBound_637 (A B C : Submodule K W) : relativeFinrank A C ≤ relativeFinrank A B + relativeFinrank B C := by
  have h1 := finrankEq_105 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    rkBd37 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) := rkBd37 (le_inf le_sup_right le_sup_left)
  unfold APF.PPM.relativeFinrank; linarith
/-- 给出 relativeFinrank A (B ⊓ C) 的上界。 -/
theorem addBound_676 (A B C : Submodule K W) : relativeFinrank A (B ⊓ C) ≤ relativeFinrank A B + relativeFinrank A C := by
  have h1 := finrankEq_105 (A ⊔ B) (A ⊔ C)
  have h2 := finrankEq_105 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    rkBd37 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) := rkBd37 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold APF.PPM.relativeFinrank; linarith
/-- 给出 relativeFinrank (A ⊔ A') C 的上界。 -/
theorem addBound_584 (A A' C : Submodule K W) : relativeFinrank (A ⊔ A') C ≤ relativeFinrank A C + relativeFinrank A' C := by
  have h1 := finrankEq_105 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    rkBd37 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) := rkBd37 (le_inf le_sup_right le_sup_right)
  unfold APF.PPM.relativeFinrank; linarith
/-- 用线性估计证明维数的等式。 -/ theorem dualAnnihilatorEqFinrank_2 (A A' : Submodule K W) :
    relativeFinrank A.dualAnnihilator A'.dualAnnihilator = (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have e1' : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator = Module.finrank K W := by exact_mod_cast e1
  have e2' : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator = Module.finrank K W := by exact_mod_cast e2
  unfold APF.PPM.relativeFinrank
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith
/-- 利用单调性证明 a / d ≤ b / d + c / d。 -/ theorem addBound_632 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr
/-- 改写后证明 a / d ≤ 1。 -/ theorem div_le_one' {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin
end DivLeOneDualAnnihilatorInfEqTheory
open DivLeOneDualAnnihilatorInfEqTheory in
/-- 求出 x.eval (submodSubfield_11 p dep N y) 的等价表达式。 -/ theorem evalEqDep_2 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x : sm6 (IhCases ι V)) : x.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submodSubfield_11 p dep N y) ⊔ x'.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y x ⊓ smSm3 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submodSubfield_11 p dep N y) ⊓ x'.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y x ⊔ smSm3 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]
open DivLeOneDualAnnihilatorInfEqTheory in
/-- 改写后证明条件 MvPolyAlgNumbers。 -/ theorem coeffEqConstantCoeff : MvPolyAlgNumbers := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := Nat.cast_nonneg _
  have ev : ∀ w : sm6 (IhCases ι V), w.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y w).dualAnnihilator := evalEqDep_2 p dep N y
  refine ⟨ev x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold comapA finrankSubfield; rw [ev, ev, dualAnnihilatorEqFinrank_2]
  · exact div_nonneg (valueNonneg_332 _ _) hd
  · exact div_le_one' (finrankBound_94 _ _) hd
  · intro h
    unfold comapA
    rw [ev, ev, valueEqZero_1247 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold comapA; exact addBound_632 (addBound_637 _ _ _) hd
  · unfold comapA
    exact addBound_632 (by
      show relativeFinrank _ (x'.eval (submodSubfield_11 p dep N y) ⊓ x''.eval (submodSubfield_11 p dep N y)) ≤ _
      exact addBound_676 _ _ _) hd
  · unfold comapA
    exact addBound_632 (by
      show relativeFinrank (x.eval (submodSubfield_11 p dep N y) ⊔ x'.eval (submodSubfield_11 p dep N y)) _ ≤ _
      exact addBound_584 _ _ _) hd
end Arithmetic.ConstTuple
end
end

section -- P.M96158
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
omit [Fintype ι] in
/-- 分情况证明 valLtOne2 T l ≤ valLtOne2 T' l。 -/ theorem unfoldExactsLe {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valLtOne2 T l ≤ valLtOne2 T' l := by
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]
omit [Fintype ι] [DecidableEq ι] in
/-- 给出 smDep4 dep K y ω θ 的上界。 -/ theorem submodDepBound_6 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    smDep4 dep K y ω θ ≤ smDep4 dep K y ω' θ := fun _ hQ => depIffSupp5.2 fun a ha => lt_of_lt_of_le (depIffSupp5.1 hQ a ha) (suppLeSumLe h a)
/-- 用反证法证明smDep4的等式。 -/ theorem submodDepEq_3 [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) : smDep4 dep K (wittVec2 p K y) (valLtOne2 T) θ = smDep4 dep K (wittVec2 p K y') (valLtOne2 T) θ := by
  refine depE11 fun l hl => wittVecE5 ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [valLtOne2, h'])
  exact h l hT
end
/-- 改写后证明条件 PrimeDepCond_5。 -/ theorem depAux_27 : PrimeDepCond_5 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [submodDepEq_3 h]
  exact submodDepBound_6 (unfoldExactsLe hT)
end Arithmetic.ConstTuple
end
end
