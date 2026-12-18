import Conjectures.Goldbach.AlreadSlopeTwo.SuccessiveDistances
import Conjectures.Goldbach.AlreadSlopeTwo.NullSpaceCertificates
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds3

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

/-! 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 拆分轨道中的点，追踪映射前后的距离与维数。 比较相邻层上的距离，并说明不同尺度下单步估计的适用条件。 -/

section -- P.M52607
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA InjNat
/-- 利用外延性证明Function.Injective的等式。 -/ private theorem injectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
/-- 选取 χ 使 StepH χ (s.lam ^ 2)。 -/
theorem stepCondNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, LocU (pairV E₁ E₂) →
    ∃ χ : L2F L.S, StepH χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalEq_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (APF.RMA.box (T.q j (isHomMap E₁ E₂ i)) (hiN s.srMem s.lam • T.G j E₂)) ≤ 3 := by
  filter_upwards [distBound_64 n C₀, lamBound_16, powLeMul_2, lamBd2, evalE9 2 2, cLeLam 3] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJA⟩ hl₂ wrapAux p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast wrapAux.trans k₁
  have mvPolynomialIff : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by positivity), show 1 ≤ s.lam * s.t by nlinarith]
  have R₃ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(winMass s.srMem) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, opTgt⟩ := existsRootLam L p.1 (by omega) (injectiveGt_9 _ p.1 mvPolynomialIff) (poly2 T j E₁ E₂) ⌈s.lam * s.t⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distLeMul6 j hj _ _ c E₁ E₂ k₃ (injectiveGt_9 _ p.1 mvPolynomialIff) hE).trans <|
      calc 7 * s.lam * √(winMass s.srMem) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (opTgt i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * s.t)) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * s.t ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
/-- 在给定条件下推出 let z。 -/
private theorem submodMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1)
    [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Y : MSS → ZMod q') (E : MSS → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2F L.S), sm7 T j δ yo → LocU X → LocU E → Indep X (pairV Y E) → StabFix E y → dist y (hiN s.srMem s.lam • T.G j E) ≤ s.tiA 17 →
    (∀ v ≤ s.boxSubmodZMod C₀ + 1, eventProb (fun ω => rkBd p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      rkBd p.1 n (mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω)) y)
    (∀ i, StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * s.t ^ 2 * s.lam) → L.StepSubSubalgebraEndCond (boxMod2 _) (s.tiA 16) z ξ →
    StepH ξ (s.lam ^ 5) → sm7 T j (δ + s.erA a * s.lam) (locA3 X (stabProj X (L.evalEq_14 0 ξ))) := by
  filter_upwards [arithmeticSubIff_11, subIffAlgClosure h₀, stepCondNeToReal n h₀, distBound_64 n C₀, distBound_63 n C₀, lamBound_24,
    logBound_57 n h₀ (ex n 0 + 1), lamBound_16, powLeMul_2, lamBound_23 a, lamPos_2, lamBd2, evalE9 2 2] with s splits cardBd evalEqMap
    modLog_2 mod modLog log ⟨_, hi⟩ ⟨_, torsionPoints, _, hτ, _⟩ subCard ⟨hValuePos_4, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX xEqZero hy wrap z hz hξ range
  let f : Fin (s.boxSubmodZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have closeA : StabFix (pairV Y E) y := xEqZero.mono smInj2
  have sr8 : ∀ i, StabFix (pairV X (pairV Y E)) (z i) := fun i =>
    smMatGt ((h.eqv.evalEqU (indepGt_7 hX iX (f i)).1).mono (injGt (f i))) (closeA.mono smInj2)
  have hs : LowAct L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (cardBd p) (fun i => ⟨sr8 i, hz i⟩) hξ range
  have hu := submodMatrix_47 L hValuePos_4.le sr8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith
  have hLamEq_26 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t := Real.coe_toNNReal _ (by nlinarith)
  have hToNNRealEqCoeToNNReal_8 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (smMat11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · refine (finrankBoundLoc (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.boxSubmodZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * s.t).toNNReal)
      (hLamEq_26.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => modLog_2 p W T j hj _ hLamEq_26.ge (hLamEq_26.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF fractionRingMvPolynomial_13).trans (by linarith)
    obtain ⟨χ, hFin, fin, dg, opTgt⟩ := evalEqMap p W T L j hj E₁ E₂ hE
    exact ⟨χ, hFin.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hValuePos_4.le).trans torsionPoints, opTgt⟩
  · refine (locGtLam h hX iX f closeA hu hs (a := (s.t ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hToNNRealEqCoeToNNReal_8]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s.t), pow (show 2 ≤ 5 by norm_num)]
    · refine modLog _ _ (submodSizeSubmodCond hX'.1) (by rw [hToNNRealEqCoeToNNReal_8]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [radiusentropy hX'.1, hX'.H, ZMod.card, hToNNRealEqCoeToNNReal_8]
      nlinarith
/-- 构造满足模整数环条件的 u。 -/ theorem arithmeticSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (sm29 : ResGG p.1)
    (S : DenseD sm29 n s.lam s.srMem) (j : ℕ), j < n → ∀ (B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)))
    (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringAux_19 : sm29.M.F),
    sm7 S.T j δ yo → StepH (yo B.X) R → radius (yo B.X) ≤ s.t ^ 2 * s.lam → R + 3 * s.lam * s.t ≤ r * s.polyMvP 16 →
    (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → StepStep subringAux_19 (s.polyMvP 16) (r * s.polyMvP 16) →
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E))) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ StepH u (R + 2 * s.lam * s.t) ∧ sm7 S.T j (δ + s.erA a * s.lam) (locA3 B.X (stabProj B.X u)) ∧
      ∀ σ, Function.Injective (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData sm29.mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • subringAux_19) σ 0) (S.evalEqZero2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [submodMatrixLeFinrankBound n h₀ a, zModLeFinrankBound n h₀, subIffAlgClosure h₀, lamBound_24, lamBound_16, powLeMul_2, lamPos_2, lamBd2, evalEqDep n]
    with s shadow hat cardBd clip ⟨hw, hi⟩ ⟨polyMvP, _, hLamEqBy_3, hτ, cellA⟩ ⟨hValuePos_4, _, hπ⟩ ⟨ht, hl, hJA⟩ hn p sm29 S j hj B yo δ R e r
    subringAux_19 h hR hm hr hr' hz he
  obtain ⟨E, hE, hBddDeg2, inlA2, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))).1
  have hR₀ : 0 ≤ R := (valNN _).trans (hR.filterLeB S.W.mass).1
  have lt : 1 ≤ s.lam * s.t := by nlinarith
  rw [polyMvP] at hr hr'
  have coe : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := hiN s.srMem s.lam • (S.T.G j E).truncate s.t.toNNReal
  have xEqZero : StabFix E y := smMat7 (fun g hg => by rw [actStepCondEq, (S.T.eqvReflMat j hj.le).eqv.evalEqU hE.1 g hg]) _
  have ry : StepH y (2 * s.lam * s.t) := ((stepH2 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN s.srMem s.lam • S.T.G j E) ≤ s.tiA 17 := by
    rw [RMA.distE, dist_comm]
    refine clip _ _ (S.T.hPowEqMul j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.hPowEqMul j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have subringAux_507 : StepH (APF.RMA.box (yo B.X) y) (R + 2 * s.lam * s.t) := hR.box ry
  have small : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmodZMod C₀ + 1), StepH (B.g (i + 1) • (APF.RMA.box (yo B.X) y)) (R + 2 * s.lam * s.t) := fun i =>
    (stepH3 (δ := 0) _).1 subringAux_507
  have oneInf : (fun i : Fin (s.boxSubmodZMod C₀ + 1) => B.g (i + 1) • (APF.RMA.box (yo B.X) y)) =
      fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω)) y) :=
    funext fun i => by rw [isoWithEq, h.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (inlA2 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exMatIsUnit (cardBd p) hValuePos_4 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ algebraMapEqSingle
  obtain ⟨err, e₀, e₁, e₂⟩ := differentialEqEval S L (ϑ := s.polyMvP 16) (r := r) (by rw [← NNReal.coe_pos, polyMvP]; exact hValuePos_4) (cardBd p) hJ₀
    (cellA r hr').1 (by positivity) (by rw [polyMvP]; linarith) (fun i => B.g (i + 1)) subringAux_507 hz (polyMvP ▸ hξ)
  refine ⟨L.evalEq_14 0 ξ, err, e₀, e₁, (L.stepCondIff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hBddDeg2 xEqZero hy wrap (fun i => ?_) (oneInf ▸ hξ)
      (range.mono small)
    rw [← oneInf]
    refine ⟨(algebraMapEqSingle i).mono small, ?_⟩
    rw [radius, ← valEqZero4 (B.g (i + 1)), dist_smul, ← radius]
    nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]
  · have hDistBoundEq := distBd (yo B.X) (hiN s.srMem s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist8] at hDistBoundEq
    rw [polyMvP]
    linarith [dist_triangle subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E))) (S.evalEqZero2 (APF.RMA.box (yo B.X) y)), he E hE,
      (cellA r hr').2]
end APF.ResGeo
end
end

section -- P.M43153
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA InjNat
/-- 利用外延性证明Function.Injective的等式。 -/ private theorem absoluteInjectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
/-- 选取 χ 使 StepH χ (s.lam ^ 2)。 -/ theorem Arithmetic.AbsCast.stepCondNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, LocU (pairV E₁ E₂) →
    ∃ χ : L2F L.S, StepH χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalEq_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (APF.RMA.box (T.q j (isHomMap E₁ E₂ i)) (hiN s.srMem s.lam • T.G j E₂)) ≤ 3 := by
  filter_upwards [Arithmetic.AbsCast.distBound_64 n C₀, Arithmetic.AbsCast.lamBound_16, Arithmetic.AbsCast.powLeMul_2, Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalE9 2 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 3 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJA⟩ hl₂ wrapAux p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast wrapAux.trans k₁
  have mvPolynomialIff : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by positivity), show 1 ≤ s.lam * s.t by nlinarith]
  have R₃ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(winMass s.srMem) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, opTgt⟩ := existsRootLam L p.1 (by omega) (absoluteInjectiveGt_9 _ p.1 mvPolynomialIff) (poly2 T j E₁ E₂) ⌈s.lam * s.t⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distLeMul6 j hj _ _ c E₁ E₂ k₃ (absoluteInjectiveGt_9 _ p.1 mvPolynomialIff) hE).trans <|
      calc 7 * s.lam * √(winMass s.srMem) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (opTgt i).trans (by linarith)⟩
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ 2 * s.lam * (2 * (s.lam * s.t)) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * s.t ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
/-- 在给定条件下推出 let z。 -/ private theorem Arithmetic.AbsCast.submodMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1)
    [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Y : MSS → ZMod q') (E : MSS → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2F L.S), sm7 T j δ yo → LocU X → LocU E → Indep X (pairV Y E) → StabFix E y → dist y (hiN s.srMem s.lam • T.G j E) ≤ s.tiA 17 →
    (∀ v ≤ s.boxSubmodZMod C₀ + 1, eventProb (fun ω => rkBd p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      rkBd p.1 n (mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω)) y)
    (∀ i, StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * s.t ^ 2 * s.lam) → L.StepSubSubalgebraEndCond (boxMod2 _) (s.tiA 16) z ξ →
    StepH ξ (s.lam ^ 5) → sm7 T j (δ + s.erA a * s.lam) (locA3 X (stabProj X (L.evalEq_14 0 ξ))) := by
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_11, Arithmetic.AbsCast.subIffAlgClosure h₀, Arithmetic.AbsCast.stepCondNeToReal n h₀,
    Arithmetic.AbsCast.distBound_64 n C₀, Arithmetic.AbsCast.distBound_63 n C₀, Arithmetic.AbsCast.lamBound_24,
    Arithmetic.AbsCast.logBound_57 n h₀ (ex n 0 + 1) (by unfold ex; omega), Arithmetic.AbsCast.lamBound_16, Arithmetic.AbsCast.powLeMul_2,
    Arithmetic.AbsCast.lamBound_23 a (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.lamPos_2, Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalE9 2 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s splits cardBd evalEqMap
    modLog_2 mod modLog log ⟨_, hi⟩ ⟨_, torsionPoints, _, hτ, _⟩ subCard ⟨hValuePos_4, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX xEqZero hy wrap z hz hξ range
  clear hAddLeArith_2
  let f : Fin (s.boxSubmodZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have closeA : StabFix (pairV Y E) y := xEqZero.mono smInj2
  have sr8 : ∀ i, StabFix (pairV X (pairV Y E)) (z i) := fun i =>
    smMatGt ((h.eqv.evalEqU (indepGt_7 hX iX (f i)).1).mono (injGt (f i))) (closeA.mono smInj2)
  have hs : LowAct L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (cardBd p) (fun i => ⟨sr8 i, hz i⟩) hξ range
  have hu := submodMatrix_47 L hValuePos_4.le sr8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith
  have hLamEq_26 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t := Real.coe_toNNReal _ (by nlinarith)
  have hToNNRealEqCoeToNNReal_8 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (smMat11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · refine (finrankBoundLoc (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.boxSubmodZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * s.t).toNNReal)
      (hLamEq_26.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => modLog_2 p W T j hj _ hLamEq_26.ge (hLamEq_26.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF fractionRingMvPolynomial_13).trans (by linarith)
    obtain ⟨χ, hFin, fin, dg, opTgt⟩ := evalEqMap p W T L j hj E₁ E₂ hE
    exact ⟨χ, hFin.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hValuePos_4.le).trans torsionPoints, opTgt⟩
  · refine (locGtLam h hX iX f closeA hu hs (a := (s.t ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hToNNRealEqCoeToNNReal_8]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s.t), pow (show 2 ≤ 5 by norm_num)]
    · refine modLog _ _ (submodSizeSubmodCond hX'.1) (by rw [hToNNRealEqCoeToNNReal_8]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [radiusentropy hX'.1, hX'.H, ZMod.card, hToNNRealEqCoeToNNReal_8]
      nlinarith
/-- 构造满足模整数环条件的 u。 -/ theorem Arithmetic.AbsCast.arithmeticSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (sm29 : ResGG p.1)
    (S : DenseD sm29 n s.lam s.srMem) (j : ℕ), j < n → ∀ (B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)))
    (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringAux_19 : sm29.M.F),
    sm7 S.T j δ yo → StepH (yo B.X) R → radius (yo B.X) ≤ s.t ^ 2 * s.lam → R + 3 * s.lam * s.t ≤ r * s.polyMvP 16 →
    (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → StepStep subringAux_19 (s.polyMvP 16) (r * s.polyMvP 16) →
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E))) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ StepH u (R + 2 * s.lam * s.t) ∧ sm7 S.T j (δ + s.erA a * s.lam) (locA3 B.X (stabProj B.X u)) ∧
      ∀ σ, Function.Injective (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData sm29.mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • subringAux_19) σ 0) (S.evalEqZero2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [Arithmetic.AbsCast.submodMatrixLeFinrankBound n h₀ a (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.zModLeFinrankBound_2 n h₀, Arithmetic.AbsCast.subIffAlgClosure h₀, Arithmetic.AbsCast.lamBound_24, Arithmetic.AbsCast.lamBound_16,
    Arithmetic.AbsCast.powLeMul_2, Arithmetic.AbsCast.lamPos_2, Arithmetic.AbsCast.lamBd2, Arithmetic.AbsCast.evalEqDep n (Arithmetic.AbsCast.xLeSr2 (n : ℝ))]
    with s shadow hat cardBd clip ⟨hw, hi⟩ ⟨polyMvP, _, hLamEqBy_3, hτ, cellA⟩ ⟨hValuePos_4, _, hπ⟩ ⟨ht, hl, hJA⟩ hn p sm29 S j hj B yo δ R e r
    subringAux_19 h hR hm hr hr' hz he
  clear hAddLeArith_2
  obtain ⟨E, hE, hBddDeg2, inlA2, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))).1
  have hR₀ : 0 ≤ R := (valNN _).trans (hR.filterLeB S.W.mass).1
  have lt : 1 ≤ s.lam * s.t := by nlinarith
  rw [polyMvP] at hr hr'
  have coe : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := hiN s.srMem s.lam • (S.T.G j E).truncate s.t.toNNReal
  have xEqZero : StabFix E y := smMat7 (fun g hg => by rw [actStepCondEq, (S.T.eqvReflMat j hj.le).eqv.evalEqU hE.1 g hg]) _
  have ry : StepH y (2 * s.lam * s.t) := ((stepH2 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN s.srMem s.lam • S.T.G j E) ≤ s.tiA 17 := by
    rw [RMA.distE, dist_comm]
    refine clip _ _ (S.T.hPowEqMul j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.hPowEqMul j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have subringAux_507 : StepH (APF.RMA.box (yo B.X) y) (R + 2 * s.lam * s.t) := hR.box ry
  have small : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmodZMod C₀ + 1), StepH (B.g (i + 1) • (APF.RMA.box (yo B.X) y)) (R + 2 * s.lam * s.t) := fun i =>
    (stepH3 (δ := 0) _).1 subringAux_507
  have oneInf : (fun i : Fin (s.boxSubmodZMod C₀ + 1) => B.g (i + 1) • (APF.RMA.box (yo B.X) y)) =
      fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω)) y) :=
    funext fun i => by rw [isoWithEq, h.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (inlA2 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exMatIsUnit (cardBd p) hValuePos_4 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ algebraMapEqSingle
  obtain ⟨err, e₀, e₁, e₂⟩ := differentialEqEval S L (ϑ := s.polyMvP 16) (r := r) (by rw [← NNReal.coe_pos, polyMvP]; exact hValuePos_4) (cardBd p) hJ₀
    (cellA r hr').1 (by positivity) (by rw [polyMvP]; linarith) (fun i => B.g (i + 1)) subringAux_507 hz (polyMvP ▸ hξ)
  refine ⟨L.evalEq_14 0 ξ, err, e₀, e₁, (L.stepCondIff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hBddDeg2 xEqZero hy wrap (fun i => ?_) (oneInf ▸ hξ)
      (range.mono small)
    rw [← oneInf]
    refine ⟨(algebraMapEqSingle i).mono small, ?_⟩
    rw [radius, ← valEqZero4 (B.g (i + 1)), dist_smul, ← radius]
    nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]
  · have hDistBoundEq := distBd (yo B.X) (hiN s.srMem s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist8] at hDistBoundEq
    rw [polyMvP]
    linarith [dist_triangle subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E))) (S.evalEqZero2 (APF.RMA.box (yo B.X) y)), he E hE,
      (cellA r hr').2]
end
end
end

section -- P.M48670
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA MatIsSymmCases
/-- 选取 θ 使 f₀ θ ≤ B₀ + τ * B。 -/ theorem EvalGtNcard.addBound_154 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → sm12 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : EvalGtNcard ε' fun p => (𝔼 θ, f θ p) ≤ B) : ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ EvalGtNcard (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (sm12 C₀ J)
  set good : Finset (sm12 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine UFRep.filterLeM _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have powLeMul4 : EvalGtNcard ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine imLeTrans _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact sm12.rkLeNcard good
  exact (powLeMul4.depGt hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 利用单调性证明 dist G (stabProj B.Y G) ≤ 3 * s.erA a。 -/ theorem distLeMul_33 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → dist G (stabProj B.Y G) ≤ 3 * s.erA a := by
  filter_upwards [bLeDist hA h₀ 1, arSubIff n (le_trans (by norm_num) h₀), MatPosBits.hat, valPos13 h₀, mulBd7 1 a,
    antitoneBd, evalEqDep 4, evalE9 2 1, lamBd 1 c, cBd 1] with s hd mulEqCard hat hP tiA erA ht hl hJA hJ₁ 𝒮 j hj B G hG
  have size : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valE2 : LocU B.Y := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).2.1
  have hSizeEq_7 := mulEqCard _ B.Y size valE2
  refine distBd30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflMat j hj.le).eqv) hSizeEq_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : s.erA a ≤ 1 / 4 := (erA.2.1 ha).trans (by rw [Sc.erA, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeRk (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeEq_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFil p.1 (g • G)) (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))]
omit hA h₀ in
/-- 给出 radius (stabProj B.X u) ^ 2 的上界。 -/ theorem logDetEq {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (_hy : y.mom1 = 0) (hG : G.mom1 = 0) (distAux_15 : dist y (stabProj B.X y) ≤ κ)
    (evalAlgebraMapAux_5 : dist G (stabProj B.Y G) ≤ ε) (off : ∃ I, RenamingDisjoint I G ∧ coordIdx q B.natural3 ∉ I) (hz : dist z₀ (APF.RMA.box y (ϱ • G)) ≤ κ)
    (pos : cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G)) (hu : |u.mom1| ≤ κ) (hκ : κ ≤ 1) (hm : radius y + ϱ * radius G + 1 ≤ m) :
    radius (stabProj B.X u) ^ 2 ≤ radius y ^ 2 - (radius z₀ ^ 2 - radius u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (indepIff.1 (B.valE2 hq hq')).2.2
  have infPlace : 0 ≤ κ := dist_nonneg.trans hz
  have real75 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨mvPBd4, hErr_12⟩ := smMatCl (X := A.M.F) B.X
  obtain ⟨ratFunc_6, hRatFunc_13⟩ := smMatCl (X := A.M.F) B.Y
  have suppE : ∀ x : A.M.F, cPair x (stabProj B.X y) = 0 → |cPair x y| ≤ radius x * κ := fun x hx => by
    simpa [hx] using (matLeDist2 x y (stabProj B.X y)).trans (mul_le_mul_of_nonneg_left distAux_15 (valNN x))
  have hPowEqAeval : |cPair G y| ≤ radius G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact suppE G (matEqZero6 (Finset.disjoint_singleton_right.2 hX) (matH2 hG) hI
      (projEqRenamingZEq (dependsCoord q B.natural3) y))
  have hSupportEqEq := suppE _ (matEqZero3 indep.symm (matH2 (valueEqZero_100 B.Y hG)) (smMat11 _ _) (smMat11 _ _))
  have distEq_47 : radius (stabProj B.Y G) ^ 2 = radius G ^ 2 - dist G (stabProj B.Y G) ^ 2 := projEqDist ratFunc_6 hRatFunc_13 G
  have short : radius (stabProj B.Y G) ≤ radius G := projBd ratFunc_6 hRatFunc_13 G
  have low : ϱ * radius (stabProj B.Y G) ^ 2 - 2 * κ * radius (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) := by
    have self : cPair G (stabProj B.Y G) = radius (stabProj B.Y G) ^ 2 := (projE ratFunc_6 hRatFunc_13 G).2.1
    have box := matBd (stabProj B.Y G) y (ϱ • G)
    have evalBd := (matLeDist (stabProj B.Y G) (APF.RMA.box y (ϱ • G)) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (valNN _))
    rw [matE2, matE _ G, self] at box
    rw [matE _ z₀] at evalBd
    linarith [(abs_le.1 hSupportEqEq).1]
  have submodAux_179 : _ ≤ radius (stabProj B.Y u) ^ 2 := powLeProj ratFunc_6 hRatFunc_13 (smMat11 B.Y G) real75 (by positivity) low
  have split : radius (stabProj B.X u) ^ 2 + radius (stabProj B.Y u) ^ 2 ≤ radius u ^ 2 + radius (polyIff u) ^ 2 :=
    starE clAux2.1 clAux2.2 mvPBd4 hErr_12 ratFunc_6 hRatFunc_13 (fun x hx => by
      rw [show CAT0.proj _ x = polyIff x from polyIff4 indep hx]
      exact (projE clAux2.1 clAux2.2 x).1) u
  have inv : radius (polyIff u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (valNN _) ((distBd16 u).trans hu) 2
  have hErr_7 := powEqMat y (ϱ • G)
  have hErr_6 := spanLeCard y (ϱ • G)
  rw [val3] at hErr_7 hErr_6
  rw [matE2, matE y] at hErr_7
  have up : radius z₀ ^ 2 ≤ (radius (APF.RMA.box y (ϱ • G)) + κ) ^ 2 := pow_le_pow_left₀ (valNN _) ((distBd15 _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (stabProj B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg evalAlgebraMapAux_5 2
  have y₀ := valNN y
  have G₀ : 0 ≤ ϱ * radius G := mul_nonneg real75 (valNN G)
  have e₁ : κ * (ϱ * radius (stabProj B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * radius (APF.RMA.box y (ϱ • G)) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * cPair G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hPowEqAeval).2 real75
    have : κ * (ϱ * radius G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [distEq_47] at submodAux_179
  linarith
omit hA in
/-- 选取 σ 使 Function.Injective (boxMod2 ℚ ∘ σ)。 -/ private theorem injectiveLeErr : ∀ᶠ s : Sc in subIff2, ∀ (r : ℕ) (z : Fin (s.boxSubmodZMod C₀ + 1) → A.M.F)
    (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (∀ i, StepStep (z i) (s.polyMvP 16) (r * s.polyMvP 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxMod2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
        (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ 1 ∧
      EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧ ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [mulLeLam_2 h₀, cLeLam 11, valPos13 h₀, antitoneBd] with s sizes hl hP anti r z err hr hz e₀ e₁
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
/-- 构造满足距离条件的 u。 -/ private theorem errGtLam (a' : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), InitH d 𝒮 B G ς D' → MvPIsLeft d 𝒮 B y R D ε →
    GaloisConjugateShifts d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) ∧ EvalGtNcard (ε + ς + s.tiA 16) fun p =>
        StepH (u p) (R + 2 * s.lam * s.t) ∧ sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X (u p))) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1 := by
  classical
  filter_upwards [arithmeticSubIff_12 n h₀ a', evalEqDep 3, cLeLam 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨suppLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : sm12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ suppLeLog →
        StepH u (R + 2 * s.lam * s.t) ∧ sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X u)) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 u) ≤ √(err σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ suppLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, opTgt⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := distBd15 ((𝒮 p).evalEqZero2 (yo B.X)) (A.reduceFil p.1 y)
      rw [((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) r (A.reduceFil p.1 z₀) sh range size hz.low hr
      ((stepCondRes p.1).2 hz.cellA) fun E hE => by
        have box := distBd (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 (yo B.X))
          (hiN s.srMem s.lam • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
        rw [RMA.distE] at box
        rw [(𝒮 p).coneMatEq, (𝒮 p).isoEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.srMem s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, suppLeLog, card, e₂⟩
/-- 给出 radius y' ^ 2 的上界。 -/ private theorem powLeLam_10 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    MvPIsLeft d 𝒮 B y R D ε → GaloisConjugateShifts d C₀ s y G R D' r z₀ → radius y ≤ 2 * s.t * s.lam → radius u ≤ s.lam ^ 4 →
    u.mom1 = z₀.mom1 → cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) → dist y' (stabProj B.X u.negShift) ≤ s.tiA 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * s.erA a * s.lam ^ 2 := by
  filter_upwards [distLeMul_33 hA h₀ a c ha, evalEqDep 3, evalE9 140 1, cLeLam 10, oneLeLam_2 a, antitoneBd]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos opTgt hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := arithmeticLeLam l₀.le (by linarith)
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
  have real41 : radius G ≤ s.t + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN s.srMem s.lam * radius G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ real41 (valNN G) (by positivity)
    nlinarith
  have contDiffAtE := logDetEq B (s.leLeftLamLe ..) (s.leLeftLamLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.opTgt.trans cellA) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiA 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.tiA 2 * (7 * s.t * s.lam) = s.tiA 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.tiA 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.srMem s.lam : ℝ) ^ 2 * (3 * s.erA a) ^ 2 ≤ 36 * s.erA a * s.lam ^ 2 := have := anti.1 a
    calc _ = (hiN s.srMem s.lam : ℝ) ^ 2 * (9 * s.erA a * s.erA a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.erA a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.erA a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.erA a * s.lam ^ 2 := by nlinarith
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
/-- 构造满足半径条件的 a。 -/ theorem lamBound_26 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → MvPIsLeft d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPIsLeft d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.erA a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.erA a' * s.lam ^ 2 ∧ MatAlg B y G (s.erA a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := dLeLam hA h₀ c
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, errGtLam (d := d) (n := n) h₀ a', injectiveLeErr (A := A) h₀, injectiveBound hA h₀,
    powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega), mulLeLam_2 h₀, evalEqDep 2, evalE9 4 1, cLeLam 10, lamBd 3 (C₁ + 42),
    cBd 2, antitoneBd, powBdA19 40 0 a', oneLeLam_2 (a' + 1), mulBd7 4 (a' + 1)]
    with s label proj labelProj nodes prodEqCard drop sizes ht hl hl' hJA hJ' anti erA one tiA
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have hMulEq_85 : ∀ k, 1 ≤ k → s.tiA k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.tiA, pow_one, one_div]; gcongr)
  have hErr := hMulEq_85 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at erA hl
  have hAntiEq := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polyMvP 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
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
    have hRed3 := mul_le_mul_of_nonneg_right (arithmeticLeLam l₀.le (by linarith)) hAntiEq.le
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
end APF.ResGeo
end
end

section -- P.M65488
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
/-- 证明 InitH d 𝒮 B G ε' D。 -/ theorem arithmeticInitCond {s : Sc} {𝒮 : FamA A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : InitH d 𝒮 B G ε D) (hε : ε ≤ ε') : InitH d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
/-- 逐步推得 MvPIsLeft d 𝒮 B y R' D' ε'。 -/ theorem ratMono {s : Sc} (hs : toAffPt2 s) {𝒮 : FamA A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : MvPIsLeft d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') : MvPIsLeft d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lamStrictBd.le
  ⟨h.rat.mono hR hD, h.hDistBound_3, h.shadow.mono hε fun _ ⟨yo, sh, range, opTgt⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, opTgt.trans hl⟩⟩
/-- 逐点验证关于和的断言。 -/ theorem resLam_3 {s : Sc} {p : Nat.Primes} (S : DenseD (p := p) (A.res p) n s.lam s.srMem) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (MSS → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (opTgt : dist y (S.evalEqZero2 (yo B.X)) ≤ δ)
    (lift : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist G (S.evalEqZero2 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (APF.RMA.box y (hiN s.srMem s.lam • G))) (APF.RMA.box y (hiN s.srMem s.lam • G)) ≤ e) :
    PderivGt S.T s j (e + 2 * δ + 2 * (hiN s.srMem s.lam * ε)) q' yo := by
  set ϱ := hiN s.srMem s.lam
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
/-- 逐步推得与距离有关的存在性结论。 -/ theorem mapsToE : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), InitH d 𝒮 B G ε' D' → MvPIsLeft d 𝒮 B y R D ε → MatAlg B y G ς e →
    EvalGtNcard (ε + ε' + ς) fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGt (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [subIff6, arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, opTgt⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (resLam_3 (𝒮 p) (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) B hj.le sh.eqv opTgt lift move).mono
    (by linarith), opTgt⟩
include hA
/-- 构造满足乘方条件的 a。 -/ theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.erA b) ∧ MatAlg B y G (s.erA b) (3 * (s.erA b * s.lam) + 1) := by
  obtain ⟨a₁, honeA⟩ := ackMem (n := n) hA h₀ (b + (2 * b + 3))
  obtain ⟨a₂, hstepA⟩ := lamBound_26 (n := n) hA h₀ (b + (2 * b + 3))
  refine ⟨a₁ + a₂, fun c => ?_⟩
  obtain ⟨C₁, honeA⟩ := honeA c
  obtain ⟨C₂, hstepA⟩ := hstepA c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, honeA, hstepA, evalE9 1 (2 * b + 3), lamBd 1 (C₁ + C₂ + 2)]
    with s hs honeA hstepA hlam hJA 𝒮 j hj B G hG
  set ε := s.erA (b + (2 * b + 3)) with hε
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hε0 : 0 < ε := hs.valPos4 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpowA : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hPowEqLtFloorAddOne : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hCardLePow : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have normLeEval : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧ s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.erA b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hCardLePow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.pow20 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lamBd7 (show 2 < 3 by omega), hs.oneLeLam 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lamBd8 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.erA b ^ 2 = s.erA (2 * b) := by rw [Sc.erA, Sc.erA, ← pow_mul, mul_comm]
  refine (existsValCond (M := M) (N := fun y => radius y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.erA (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => MvPIsLeft d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (ValH := fun y => MatAlg B y G (s.erA b) (3 * (s.erA b * s.lam) + 1))
    (by have := hs.valPos4 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, ratMono hs hy (normLeEval i hi).1 (normLeEval i hi).2.1 (normLeEval i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.erA (2 * b) = s.t ^ 2 := by
      have := hs.pow20 (2 * b) 0
      rw [zero_add, Sc.erA, Sc.erA, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.erA, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hPowEqLtFloorAddOne (half_pos (mul_pos (hs.valPos4 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, sqrtLog_7⟩ := honeA 𝒮 j hj B G (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (valNN _) sqrtLog_7 2⟩
  · intro i hi y hy sqrtLog_7
    obtain ⟨hR, hD, he⟩ := normLeEval i hi
    have hLamEqAbsLeOfSqLeSq : radius y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' sqrtLog_7 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', sFinA, move⟩ := hstepA 𝒮 j hj B G y _ _ _ (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega))) hy hR
      (by linarith) (by linarith [hs.mulLeOne2 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.erA b * s.lam) ^ 2) with small | largeAux
    · have : √Ψ ≤ s.erA b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.valPos4 b) hl).le, small⟩
      exact .inl (EvalGtNcard.mono move (hs.powLeLeOneInvPosLe (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', ratMono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at largeAux
      linarith [mul_le_mul_of_nonneg_right (hs.mulBd8 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam), mul_pos hε0 (pow_pos hl 2)]
/-- 选取 a 使 KeepKeep d n C₀ j a' C'。 -/ theorem starE {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_3 d n C₀ j a c → KeepKeep d n C₀ j a' C' := by
  obtain ⟨a, hitAux⟩ := iterate (n := n) hA h₀ (a' + 1) a'.succ_pos
  refine ⟨a + (a' + 1), fun c => ?_⟩
  obtain ⟨C', hitAux⟩ := hitAux c
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, famZMod_3 h₀ h, hitAux, mapsToE (d := d) (n := n) h₀, oneLeLam_2 (a' + 1)]
    with s hs lamAux_116 hitAux hper one 𝒮
  obtain ⟨B, G, hG⟩ := lamAux_116 𝒮
  obtain ⟨y, hy, move⟩ := hitAux 𝒮 j hj B G (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBd26 a') hs.lamStrictBd.le
  refine ⟨B.natural3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBd26 a', hs.valPos4 (a' + 1)]) fun p ⟨yo, sh, hp, opTgt⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), opTgt.trans (by linarith)⟩⟩
end APF.ResGeo.MvPCases
end
end

section -- P.M27083
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA MatIsSymmCases
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 利用单调性证明 dist G (stabProj B.Y G) ≤ 3 * s.erA a。 -/ theorem Arithmetic.AbsCast.distLeMul_33 (a c : ℕ) (ha : 1 ≤ a)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : a + 1 ≤ Arithmetic.AbsCast.srA.al) (hAddLeAr : c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → dist G (stabProj B.Y G) ≤ 3 * s.erA a := by
  filter_upwards [Arithmetic.AbsCast.bLeDist hA h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.arSubIff n (le_trans (by norm_num) h₀),
    Arithmetic.AbsCast.arSubIff6, Arithmetic.AbsCast.valPos13 h₀,
    Arithmetic.AbsCast.mulBd7 1 a (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalEqDep 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 2 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hd mulEqCard hat hP tiA erA ht hl hJA hJ₁ 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr
  have size : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valE2 : LocU B.Y := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).2.1
  have hSizeEq_7 := mulEqCard _ B.Y size valE2
  refine distBd30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflMat j hj.le).eqv) hSizeEq_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : s.erA a ≤ 1 / 4 := (erA.2.1 ha).trans (by rw [Sc.erA, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeRk (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeEq_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFil p.1 (g • G)) (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))]
omit hA in
/-- 选取 σ 使 Function.Injective (boxMod2 ℚ ∘ σ)。 -/ private theorem Arithmetic.AbsCast.injectiveLeErr
    [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (r : ℕ) (z : Fin (s.boxSubmodZMod C₀ + 1) → A.M.F)
    (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (∀ i, StepStep (z i) (s.polyMvP 16) (r * s.polyMvP 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxMod2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
        (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ 1 ∧
      EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧ ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [Arithmetic.AbsCast.mulLeLam_4 h₀, Arithmetic.AbsCast.cLeLam 11 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.valPos13 h₀,
    Arithmetic.AbsCast.antitoneBd] with s sizes hl hP anti r z err hr hz e₀ e₁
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
/-- 构造满足距离条件的 u。 -/ private theorem Arithmetic.AbsCast.errGtLam (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), InitH d 𝒮 B G ς D' → MvPIsLeft d 𝒮 B y R D ε →
    GaloisConjugateShifts d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) ∧ EvalGtNcard (ε + ς + s.tiA 16) fun p =>
        StepH (u p) (R + 2 * s.lam * s.t) ∧ sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X (u p))) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1 := by
  classical
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_12 n h₀ a' (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear hAddLeArith_2
  obtain ⟨suppLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : sm12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ suppLeLog →
        StepH u (R + 2 * s.lam * s.t) ∧ sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X u)) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 u) ≤ √(err σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ suppLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, opTgt⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := distBd15 ((𝒮 p).evalEqZero2 (yo B.X)) (A.reduceFil p.1 y)
      rw [((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) r (A.reduceFil p.1 z₀) sh range size hz.low hr
      ((stepCondRes p.1).2 hz.cellA) fun E hE => by
        have box := distBd (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 (yo B.X))
          (hiN s.srMem s.lam • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
        rw [RMA.distE] at box
        rw [(𝒮 p).coneMatEq, (𝒮 p).isoEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.srMem s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, suppLeLog, card, e₂⟩
/-- 给出 radius y' ^ 2 的上界。 -/ private theorem Arithmetic.AbsCast.powLeLam_10 (a c : ℕ) (ha : 1 ≤ a)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : a + 1 ≤ Arithmetic.AbsCast.srA.al) (hAddLeAr : c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    MvPIsLeft d 𝒮 B y R D ε → GaloisConjugateShifts d C₀ s y G R D' r z₀ → radius y ≤ 2 * s.t * s.lam → radius u ≤ s.lam ^ 4 →
    u.mom1 = z₀.mom1 → cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) → dist y' (stabProj B.X u.negShift) ≤ s.tiA 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * s.erA a * s.lam ^ 2 := by
  filter_upwards [Arithmetic.AbsCast.distLeMul_33 (n := n) hA h₀ a c ha (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 140 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 10 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.oneLeLam_2 a (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos opTgt hΨ
  clear hAddLeArith_2 hAddLeAr
  have l₀ : 0 < s.lam := by linarith
  have ϱ := arithmeticLeLam l₀.le (by linarith)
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
  have real41 : radius G ≤ s.t + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN s.srMem s.lam * radius G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ real41 (valNN G) (by positivity)
    nlinarith
  have contDiffAtE := logDetEq B (s.leLeftLamLe ..) (s.leLeftLamLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.opTgt.trans cellA) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiA 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.tiA 2 * (7 * s.t * s.lam) = s.tiA 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.tiA 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.srMem s.lam : ℝ) ^ 2 * (3 * s.erA a) ^ 2 ≤ 36 * s.erA a * s.lam ^ 2 := have := anti.1 a
    calc _ = (hiN s.srMem s.lam : ℝ) ^ 2 * (9 * s.erA a * s.erA a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.erA a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.erA a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.erA a * s.lam ^ 2 := by nlinarith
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
/-- 选取 a 使 a = a' + 1。 -/ theorem Arithmetic.AbsCast.lamBound_26 (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → MvPIsLeft d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPIsLeft d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.erA a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.erA a' * s.lam ^ 2 ∧ MatAlg B y G (s.erA a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hAr2, label⟩ := Arithmetic.AbsCast.dLeArith hA h₀ c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, proj⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ 16 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label, proj, Arithmetic.AbsCast.errGtLam (d := d) (n := n) h₀ a' (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.injectiveLeErr (A := A) h₀, Arithmetic.AbsCast.injectiveBound hA h₀,
    Arithmetic.AbsCast.powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulLeLam_4 h₀, Arithmetic.AbsCast.evalEqDep 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 4 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 10 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 3 (C₁ + 42) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.powBdA19 40 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 4 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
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
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at erA hl
  have hAntiEq := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polyMvP 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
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
    have hRed3 := mul_le_mul_of_nonneg_right (arithmeticLeLam l₀.le (by linarith)) hAntiEq.le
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

section -- P.M34938
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 a 使 SubIffFamCond_2 d n C₀ j a' C'。 -/ theorem eval8 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeep d n C₀ j a c → SubIffFamCond_2 d n C₀ j a' C' := by
  obtain ⟨r, a₁, hloc⟩ := existsSubIffIsDense n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2 + r, fun c => ?_⟩
  obtain ⟨C', range117⟩ := isRatGtDist_2 (n := n) hA h₀ r 3 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, h, hloc, range117, isRelBind (n := n) hA h₀ 4, arithmeticSubIff_13 n h₀, arithmeticBound_2 n h₀, lamBd 1 C',
    oneLeLam_2 (a₁ + a' + 2), mulBd7 3 (a' + 1)] with s hs h hloc range117 hcop hper small hJA one tiA 𝒮
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) ne
  have hXY := B.valE2 (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _)
  obtain ⟨hX, hY, ind⟩ := indepIff.1 hXY
  have hW : LocU (mvPPoly2 B.X (lieLeNorm B.Y)) := indepEquiv hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (sumLeCard n j)) hy
  have isRelBind := hcop 𝒮 w _ _ (fun p => stabProj B.Y (APF.RMA.box (s.matZMod r • yo p B.X) (s.lamE • entF (𝒮 p).W (mvPPoly2 B.X (lieLeNorm B.Y))))) hw le_rfl
    (by linarith [hs.powBoundAux_72])
  refine ⟨B.natural2, w, hw, ((shadow.depGt hSmall_7).depGt isRelBind).mono ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.valPos4 (a' + 1), hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, mapsToE, opTgt⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p B.X)) ≤ s.erA (a₁ + a' + 2) * s.lam := by
    rw [← hs.pow20 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left opTgt (pow_pos hs.valPos5 r).le
  have hMulLeMulOfNonnegRightEq_21 := mul_le_mul_of_nonneg_right (hs.powLeLeOneInvPosLe (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh mapsToE).mono (by linarith)) hXY (by linarith [hs.oneBd14 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.erA (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [DenseD.dist8]
  exact hyh E hE
/-- 选取 a 使 SubIffFam d n C₀ j a' C'。 -/ theorem castEqV {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_2 d n C₀ j a c → SubIffFamCond_3 d n C₀ j a c → SubIffFam d n C₀ j a' C' := by
  obtain ⟨a₁, hloc⟩ := polynomialIffLeLam n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := isRatBd hA h₀ 4
  obtain ⟨C₂, hQ⟩ := submodMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega)
  refine ⟨C₂, fun h h' => ?_⟩
  filter_upwards [subIff6, h, h', hloc, prodMulDistribHprod, hQ, arithmeticBound_2 n h₀, coordBound n h₀, arithmeticSubIff_4 n h₀,
    oneBound_58 n (C₀ := C₀) (by omega), lamBd 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBd7 1 (a' + 1)]
    with s hs h h' hloc prodMulDistribHprod hQ small mulEqCard hat base hJA one tiA 𝒮
  set δ := s.erA (a₁ + a' + 2) * s.lam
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
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.mulLePow10, hs.t]
    linarith [hs.lamBd10, hs.derivle (show 2 ≤ 4 by omega), hs.oneLeLam 2]
  have hc := hs.derivle (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, hRedEqVerts⟩ := prodMulDistribHprod y _ _ _ _ _ hy hPowLeG_3 le_rfl (by linarith [hs.oneLeLam 4])
    (by linarith [hs.powBd52]) (by linarith [hs.powBd52])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.lamBd7 (show c + 1 < c + C₁ + 2 by omega), hs.lamBd7 (show C₁ < c + C₁ + 2 by omega), hs.oneLeLam (c + C₁ + 2)]
  have hValueNonposSubmodMatrix : ∀ p, ∃ valueNonpos : (𝒮 p).W.M.F, StabFix (pairV B.X B.Y) valueNonpos ∧ (SubmodSubmodCondCond (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) →
        dist valueNonpos (APF.RMA.box (yh p E₁) (s.lamE • (𝒮 p).T.G j E₂)) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erA a₁ * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos)) ≤ s.erA a₁ * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos))) ≤ s.erA a₁ * s.lam → ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) →
        dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos)) ((𝒮 p).T.q j E) ≤ s.erA (a' + 1) * s.lam)) := fun p => by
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
/-- 选取 a 使 SubIffFamCond_3 d n C₀ (j + 1) a' C'。 -/ theorem maxIdealId2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFam d n C₀ j a c → SubIffFamCond_3 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := distLeLam_4 n h₀ (a' + 1)
  refine ⟨a' + 1 + r, fun c => ?_⟩
  obtain ⟨C', range117⟩ := isRatGtDist_2 (n := n) hA h₀ r 5 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, h, hloc, range117, arSubIff3 (n := n) hA h₀ 1, arithmeticBound_2 n h₀, oneBd15 n,
    oneLeLam_2 (a' + 1), mulBd7 2 (a' + 1)] with s hs h hloc range117 hSupE small hG one tiA 𝒮 V mulEqCard hV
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
  have leRfl_3 : RedFun 𝒮 (2 * s.erA (a' + 1)) (5 * s.erA (a' + 1)) (s.lamE⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine EvalGtNcard.mono (EvalGtNcard.depGt lift' hSmall_7) (by linarith [hs.powLeLeOneInvPosLe (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.reduceFil p.1 (g • y)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.q j (E₀ p))) ≤ s.erA (a' + 1) * s.lam := by
      rw [← hs.pow20 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (dist12 p)) (pow_pos hs.valPos5 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist8, DenseD.isoEqEq] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := RMA.distE s.lamE (A.reduceFil p.1 (s.lamE⁻¹ • w)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G (j + 1) E))
    rw [AGG.resE, smul_smul, mul_inv_cancel₀ hGLeLam, one_smul, hs.lamE, ← AGG.resE] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have subfieldEq_2 := hs.mulLeOne2 a'.succ_pos
  obtain ⟨G, hShadow, submodExpEq_7⟩ := hSupE 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.eqvReflMat _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith)
    (hw.smul hA s.lamE⁻¹) leRfl_3
  refine ⟨G, hShadow.mono le_rfl ?_, submodExpEq_7.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lamE]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.logBd2)
  all_goals linarith [hs.addBd26 a', hs.valPos4 (a' + 1), hs.valuePos_21 1]
end APF.ResGeo.MvPCases
end
end

section -- P.M70276
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 a 使 KeepKeep d n C₀ j a' C'。 -/ theorem existsStarEqAevalEq {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_3 d n C₀ j a c → KeepKeep d n C₀ j a' C' := MvPCases.starE hA h₀ hj a'
/-- 选取 a 使 SubIffFamCond_2 d n C₀ j a' C'。 -/ theorem existsAevalEq {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeep d n C₀ j a c → SubIffFamCond_2 d n C₀ j a' C' := MvPCases.eval8 hA h₀ hj a'
/-- 选取 a 使 SubIffFam d n C₀ j a' C'。 -/ theorem existsUnusedSectionVars {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_2 d n C₀ j a c → SubIffFamCond_3 d n C₀ j a c → SubIffFam d n C₀ j a' C' := MvPCases.castEqV hA h₀ hj a'
/-- 选取 a 使 SubIffFamCond_3 d n C₀ (j + 1) a' C'。 -/ theorem existsUnusedSectionVars_2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFam d n C₀ j a c → SubIffFamCond_3 d n C₀ (j + 1) a' C' := MvPCases.maxIdealId2 hA h₀ hj a'
/-- 证明 SubIffFamCond_3 d n C₀ 0 a 0。 -/ theorem unusedSectionVarsAux (a : ℕ) : SubIffFamCond_3 d n C₀ 0 a 0 :=
  MvPCases.filterUpwardsIsRat hA a
end APF.ResGeo
end
end

section -- P.M09196
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.Reg.srA]
open RMA
section FilterPrimesPrimes
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end FilterPrimesPrimes
/-- 利用单调性证明与模整数环有关的存在性结论。 -/ theorem Arithmetic.Reg.zModLeFinrankBound_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logLeRk2 n C₀ (k + 1)) (s.logLeRk2 n C₀ k), ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm B.Y) ∧
      Indep B.X (pairV B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmodZMod C₀ + 1,
      eventProb (fun ω => rkBd p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ rkBd p.1 n (mvPPoly2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [Arithmetic.Reg.arSubIff n (C₀ := C₀) (by omega), Arithmetic.Reg.arSubIff6, Arithmetic.Reg.addLePow_8 n h₀,
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num))] with s mulEqCard hat wrap hJA p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))
  obtain ⟨E₀, dist12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBddDeg2, inlA2⟩ := zModEqE B dist12
  refine ⟨E, hE, hBddDeg2, inlA2, fun v hvAux => (zModLeSubmod_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
/-- 利用单调性证明 dist (T.q j L) (T.q j L') ≤ 1。 -/ theorem Arithmetic.Reg.distBound_63 (n C₀ : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)), ∀ j < n, ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [Arithmetic.Reg.nLeLam 2 (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.logBound_50 n C₀, Arithmetic.Reg.lamBound_16,
    Arithmetic.Reg.cLeLam 8 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num))] with s binBd log ⟨_, hi⟩ hl hJA p W _
    T j hj L L' hL hL' h
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have opTgt := distLeBinEnt (T.hLt2 j hj).eqv (valIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulReal
  have dimA := binBd _ _ (by positivity) le_rfl (log p)
  have small : s.tiA 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at opTgt
  refine opTgt.trans (le_trans ?_ (dimA.trans small))
  gcongr
  nlinarith
/-- 以 s.tiA 17 为上界。 -/ theorem Arithmetic.Reg.distBound_64 (n C₀ : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)), ∀ j < n, ∀ a : ℝ≥0, s.lam * (Arithmetic.Reg.sumEv s) ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, LocU (pairV E₁ E₂) →
    dist (poly2 T j E₁ E₂ c) ((poly2 T j E₁ E₂ c).truncate a) ≤ s.tiA 17 := by
  filter_upwards [Arithmetic.Reg.distBd23 17 (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.lamBound_16, Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.evalEqDep (1600 * (n + 1)) (Arithmetic.Reg.addLeSubring_10 n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (poly2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valNN _) (by linarith)
    linarith [spanLeCard (T.q j (isHomMap E₁ E₂ c)) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E₂), val3 (hiN (Arithmetic.Reg.srMem s) s.lam) (T.G j E₂),
      T.hLamBd j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √(Arithmetic.Reg.sumEv s) := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lam12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √(Arithmetic.Reg.sumEv s) * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√(Arithmetic.Reg.sumEv s) * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√(Arithmetic.Reg.sumEv s) * √(Arithmetic.Reg.sumEv s)) := by gcongr; linarith
    _ = s.lam * (Arithmetic.Reg.sumEv s) := by rw [Real.mul_self_sqrt (by linarith)]
/-- 以 s.tiA 17 为上界。 -/
theorem Arithmetic.Reg.lamBound_24 : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * (Arithmetic.Reg.sumEv s) * radius x ^ 2 ≤ a ^ 2 → hiN (Arithmetic.Reg.srMem s) s.lam * dist x (x.truncate a) ≤ s.tiA 17 := by
  filter_upwards [Arithmetic.Reg.distBd23 19 (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.lamBd4 2 1 17 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBound_16, Arithmetic.Reg.lamBd2] with s clip tiA ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have opTgt := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi opTgt dist_nonneg (by linarith)).trans (by simpa using tiA)
end
end
end

section -- P.M45709
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA InjNat
/-- 利用外延性证明Function.Injective的等式。 -/ private theorem regularInjectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
/-- 选取 χ 使 StepH χ (s.lam ^ 2)。 -/ theorem Arithmetic.Reg.stepCondNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.Reg.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)) (L : SubHom W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, LocU (pairV E₁ E₂) →
    ∃ χ : L2F L.S, StepH χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalEq_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (APF.RMA.box (T.q j (isHomMap E₁ E₂ i)) (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E₂)) ≤ 3 := by
  filter_upwards [Arithmetic.Reg.distBound_64 n C₀, Arithmetic.Reg.lamBound_16, Arithmetic.Reg.powLeMul_2, Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.evalE9 2 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cLeLam 3 (Arithmetic.Reg.xLeSr (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJA⟩ hl₂ wrapAux p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast wrapAux.trans k₁
  have mvPolynomialIff : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (Arithmetic.Reg.sumEv s)⌉₊ : ℝ) ≤ 2 * (s.lam * (Arithmetic.Reg.sumEv s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (Arithmetic.Reg.sumEv s) by positivity), show 1 ≤ s.lam * (Arithmetic.Reg.sumEv s) by nlinarith]
  have R₃ : (⌈s.lam * (Arithmetic.Reg.sumEv s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(winMass (Arithmetic.Reg.srMem s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, opTgt⟩ := existsRootLam L p.1 (by omega) (regularInjectiveGt_9 _ p.1 mvPolynomialIff) (poly2 T j E₁ E₂) ⌈s.lam * (Arithmetic.Reg.sumEv s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distLeMul6 j hj _ _ c E₁ E₂ k₃ (regularInjectiveGt_9 _ p.1 mvPolynomialIff) hE).trans <|
      calc 7 * s.lam * √(winMass (Arithmetic.Reg.srMem s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (opTgt i).trans (by linarith)⟩
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (Arithmetic.Reg.sumEv s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (Arithmetic.Reg.sumEv s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
/-- 在给定条件下推出 let z。 -/ private theorem Arithmetic.Reg.submodMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.Reg.srA.al) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1)
    [W.IsDense] (T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)) (L : SubHom W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Y : MSS → ZMod q') (E : MSS → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2F L.S), sm7 T j δ yo → LocU X → LocU E → Indep X (pairV Y E) → StabFix E y →
    dist y (hiN (Arithmetic.Reg.srMem s) s.lam • T.G j E) ≤ s.tiA 17 →
    (∀ v ≤ s.boxSubmodZMod C₀ + 1, eventProb (fun ω => rkBd p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      rkBd p.1 n (mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω)) y)
    (∀ i, StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * (Arithmetic.Reg.sumEv s) ^ 2 * s.lam) → L.StepSubSubalgebraEndCond (boxMod2 _) (s.tiA 16) z ξ →
    StepH ξ (s.lam ^ 5) → sm7 T j (δ + (Arithmetic.Reg.erA s) a * s.lam) (locA3 X (stabProj X (L.evalEq_14 0 ξ))) := by
  filter_upwards [Arithmetic.Reg.arithmeticSubIff_11, Arithmetic.Reg.subIffAlgClosure h₀, Arithmetic.Reg.stepCondNeToReal n h₀, Arithmetic.Reg.distBound_64 n C₀,
    Arithmetic.Reg.distBound_63 n C₀, Arithmetic.Reg.lamBound_24, Arithmetic.Reg.logBound_57 n h₀ (ex n 0 + 1) (by unfold ex; omega), Arithmetic.Reg.lamBound_16,
    Arithmetic.Reg.powLeMul_2, Arithmetic.Reg.lamBound_23 a (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.lamPos_2, Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.evalE9 2 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))] with s splits cardBd evalEqMap
    modLog_2 mod modLog log ⟨_, hi⟩ ⟨_, torsionPoints, _, hτ, _⟩ subCard ⟨hValuePos_4, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX xEqZero hy wrap z hz hξ range
  clear hAddLeArith_2
  let f : Fin (s.boxSubmodZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have closeA : StabFix (pairV Y E) y := xEqZero.mono smInj2
  have sr8 : ∀ i, StabFix (pairV X (pairV Y E)) (z i) := fun i =>
    smMatGt ((h.eqv.evalEqU (indepGt_7 hX iX (f i)).1).mono (injGt (f i))) (closeA.mono smInj2)
  have hs : LowAct L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (cardBd p) (fun i => ⟨sr8 i, hz i⟩) hξ range
  have hu := submodMatrix_47 L hValuePos_4.le sr8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (Arithmetic.Reg.sumEv s) ≤ s.lam ^ 2 := by nlinarith
  have hLamEq_26 : ((s.lam * (Arithmetic.Reg.sumEv s)).toNNReal : ℝ) = s.lam * (Arithmetic.Reg.sumEv s) := Real.coe_toNNReal _ (by nlinarith)
  have hToNNRealEqCoeToNNReal_8 : (((Arithmetic.Reg.sumEv s) ^ 2).toNNReal : ℝ) = (Arithmetic.Reg.sumEv s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (smMat11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · refine (finrankBoundLoc (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.boxSubmodZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (Arithmetic.Reg.sumEv s)).toNNReal)
      (hLamEq_26.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => modLog_2 p W T j hj _ hLamEq_26.ge (hLamEq_26.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF fractionRingMvPolynomial_13).trans (by linarith)
    obtain ⟨χ, hFin, fin, dg, opTgt⟩ := evalEqMap p W T L j hj E₁ E₂ hE
    exact ⟨χ, hFin.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hValuePos_4.le).trans torsionPoints, opTgt⟩
  · refine (locGtLam h hX iX f closeA hu hs (a := ((Arithmetic.Reg.sumEv s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hToNNRealEqCoeToNNReal_8]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (Arithmetic.Reg.sumEv s)), pow (show 2 ≤ 5 by norm_num)]
    · refine modLog _ _ (submodSizeSubmodCond hX'.1) (by rw [hToNNRealEqCoeToNNReal_8]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [radiusentropy hX'.1, hX'.H, ZMod.card, hToNNRealEqCoeToNNReal_8]
      nlinarith
/-- 构造满足模整数环条件的 u。 -/ theorem Arithmetic.Reg.arithmeticSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.Reg.srA.al) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (p : sm12 C₀ s.J) (sm29 : ResGG p.1)
    (S : DenseD sm29 n s.lam (Arithmetic.Reg.srMem s)) (j : ℕ), j < n → ∀ (B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)))
    (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringAux_19 : sm29.M.F),
    sm7 S.T j δ yo → StepH (yo B.X) R → radius (yo B.X) ≤ (Arithmetic.Reg.sumEv s) ^ 2 * s.lam → R + 3 * s.lam * (Arithmetic.Reg.sumEv s) ≤ r * s.polyMvP 16 →
    (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → StepStep subringAux_19 (s.polyMvP 16) (r * s.polyMvP 16) →
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN (Arithmetic.Reg.srMem s) s.lam • S.T.G j E))) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ StepH u (R + 2 * s.lam * (Arithmetic.Reg.sumEv s)) ∧
      sm7 S.T j (δ + (Arithmetic.Reg.erA s) a * s.lam) (locA3 B.X (stabProj B.X u)) ∧ ∀ σ, Function.Injective (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData sm29.mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • subringAux_19) σ 0) (S.evalEqZero2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [Arithmetic.Reg.submodMatrixLeFinrankBound n h₀ a (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.zModLeFinrankBound_2 n h₀,
    Arithmetic.Reg.subIffAlgClosure h₀, Arithmetic.Reg.lamBound_24, Arithmetic.Reg.lamBound_16, Arithmetic.Reg.powLeMul_2, Arithmetic.Reg.lamPos_2,
    Arithmetic.Reg.lamBd2, Arithmetic.Reg.evalEqDep n (Arithmetic.Reg.xLeSr2 (n : ℝ))]
    with s shadow hat cardBd clip ⟨hw, hi⟩ ⟨polyMvP, _, hLamEqBy_3, hτ, cellA⟩ ⟨hValuePos_4, _, hπ⟩ ⟨ht, hl, hJA⟩ hn p sm29 S j hj B yo δ R e r
    subringAux_19 h hR hm hr hr' hz he
  clear hAddLeArith_2
  obtain ⟨E, hE, hBddDeg2, inlA2, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))).1
  have hR₀ : 0 ≤ R := (valNN _).trans (hR.filterLeB S.W.mass).1
  have lt : 1 ≤ s.lam * (Arithmetic.Reg.sumEv s) := by nlinarith
  rw [polyMvP] at hr hr'
  have coe : ((Arithmetic.Reg.sumEv s).toNNReal : ℝ) = (Arithmetic.Reg.sumEv s) := Real.coe_toNNReal _ (by linarith)
  set y := hiN (Arithmetic.Reg.srMem s) s.lam • (S.T.G j E).truncate (Arithmetic.Reg.sumEv s).toNNReal
  have xEqZero : StabFix E y := smMat7 (fun g hg => by rw [actStepCondEq, (S.T.eqvReflMat j hj.le).eqv.evalEqU hE.1 g hg]) _
  have ry : StepH y (2 * s.lam * (Arithmetic.Reg.sumEv s)) := ((stepH2 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN (Arithmetic.Reg.srMem s) s.lam • S.T.G j E) ≤ s.tiA 17 := by
    rw [RMA.distE, dist_comm]
    refine clip _ _ (S.T.hPowEqMul j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.hPowEqMul j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have subringAux_507 : StepH (APF.RMA.box (yo B.X) y) (R + 2 * s.lam * (Arithmetic.Reg.sumEv s)) := hR.box ry
  have small : R + 2 * s.lam * (Arithmetic.Reg.sumEv s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmodZMod C₀ + 1), StepH (B.g (i + 1) • (APF.RMA.box (yo B.X) y)) (R + 2 * s.lam * (Arithmetic.Reg.sumEv s)) := fun i =>
    (stepH3 (δ := 0) _).1 subringAux_507
  have oneInf : (fun i : Fin (s.boxSubmodZMod C₀ + 1) => B.g (i + 1) • (APF.RMA.box (yo B.X) y)) =
      fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω)) y) :=
    funext fun i => by rw [isoWithEq, h.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (inlA2 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exMatIsUnit (cardBd p) hValuePos_4 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ algebraMapEqSingle
  obtain ⟨err, e₀, e₁, e₂⟩ := differentialEqEval S L (ϑ := s.polyMvP 16) (r := r) (by rw [← NNReal.coe_pos, polyMvP]; exact hValuePos_4) (cardBd p) hJ₀
    (cellA r hr').1 (by positivity) (by rw [polyMvP]; linarith) (fun i => B.g (i + 1)) subringAux_507 hz (polyMvP ▸ hξ)
  refine ⟨L.evalEq_14 0 ξ, err, e₀, e₁, (L.stepCondIff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hBddDeg2 xEqZero hy wrap (fun i => ?_) (oneInf ▸ hξ)
      (range.mono small)
    rw [← oneInf]
    refine ⟨(algebraMapEqSingle i).mono small, ?_⟩
    rw [radius, ← valEqZero4 (B.g (i + 1)), dist_smul, ← radius]
    nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]
  · have hDistBoundEq := distBd (yo B.X) (hiN (Arithmetic.Reg.srMem s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist8] at hDistBoundEq
    rw [polyMvP]
    linarith [dist_triangle subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN (Arithmetic.Reg.srMem s) s.lam • S.T.G j E))) (S.evalEqZero2 (APF.RMA.box (yo B.X) y)), he E hE,
      (cellA r hr').2]
end
end
end

section -- P.M88361
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ENNIsDns
variable [Arithmetic.Reg.srA]
open RMA
section
variable {s : Sc} {n C₀ p : ℕ} (h : Arithmetic.Reg.PowSqLe s n C₀ p)
include h
/-- 用线性估计证明 s.lam 为正。 -/ theorem Arithmetic.Reg.PowSqLe.lamStrictBd : 0 < s.lam := by linarith [h.hLe_6, h.powBd15]
/-- 证明 (s.lamE : ℝ) = s.lam。 -/ theorem Arithmetic.Reg.PowSqLe.lamEqEqLam : (s.lamE : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
/-- 用线性估计证明 0 ≤ (Arithmetic.Reg.srMem s) 等条件。 -/ theorem Arithmetic.Reg.PowSqLe.valNonneg19 : 0 ≤ (Arithmetic.Reg.srMem s) ∧ (Arithmetic.Reg.srMem s) ≤ 1 := by
  have ht : 2 ≤ (Arithmetic.Reg.sumEv s) := h.hLe_6
  exact ⟨by unfold Arithmetic.Reg.srMem; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
/-- 用多项式估计证明 s.lam ≤ hiN (Arithmetic.Reg.srMem s) s.lam 等条件。 -/
theorem Arithmetic.Reg.PowSqLe.lamBound_17 : s.lam ≤ hiN (Arithmetic.Reg.srMem s) s.lam ∧ (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.valNonneg19
  have := h.lamStrictBd
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  constructor <;> nlinarith
/-- 逐步推得 winMass (Arithmetic.Reg.srMem s) ≤ 1。 -/ theorem Arithmetic.Reg.PowSqLe.expBd2 : winMass (Arithmetic.Reg.srMem s) ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.valNonneg19
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
/-- 用线性估计证明 1 ≤ (Arithmetic.Reg.stabRenaming s) r 等条件。 -/
theorem Arithmetic.Reg.PowSqLe.matrixZModEqPow (r : ℕ) : 1 ≤ (Arithmetic.Reg.stabRenaming s) r ∧ ((Arithmetic.Reg.stabRenaming s) r : ℝ) = (Arithmetic.Reg.sumEv s) ^ r := by
  have : 1 ≤ (Arithmetic.Reg.sumEv s) ^ r := one_le_pow₀ (by linarith [h.hLe_6])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
/-- 利用单调性证明 4 * ϱ * zilberHeights s ≤ 1。 -/ theorem Arithmetic.Reg.PowSqLe.mulLeOne_3 {ϱ : ℝ} (hLamBd3 : ϱ ≤ 2 * s.lam) : 4 * ϱ * zilberHeights s ≤ 1 := by
  have := valNonneg23 s
  have h1 : 1 ≤ s.lam := by linarith [h.hLe_6, h.powBd15]
  have : ϱ * zilberHeights s ≤ 2 * s.lam ^ 2 * zilberHeights s := by gcongr; nlinarith
  nlinarith [h.powLeRightLeTransLe, mul_nonneg (sq_nonneg s.lam) (valNonneg23 s)]
/-- 以 s.J 为上界。 -/ theorem Arithmetic.Reg.PowSqLe.logBound_75 {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.logLeRk2 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogBd14 k hk
/-- 用线性估计证明 m / q ≤ s.J⁻¹ ^ 5。 -/ theorem Arithmetic.Reg.PowSqLe.addBd22 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.powBd9]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
/-- 借助整数运算证明 (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1)。 -/
theorem Arithmetic.Reg.PowSqLe.powBoundAux_87 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) (by omega)
/-- 给出 2 * (p : ℝ) ^ (n + 1) 的上界。 -/ theorem Arithmetic.Reg.PowSqLe.powLeAdd_5 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.logLeRk2 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.powBd9]))).trans (h.toSubmoduleBound k)
/-- 给出 (p : ℝ) ^ n / s.logLeRk2 n C₀ (k + 1) 的上界。 -/
theorem Arithmetic.Reg.PowSqLe.powBoundAux_144 (k : ℕ) : (p : ℝ) ^ n / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.toSubmoduleBound k))
  have := h.powBoundAux_87
  have : 0 < s.J := by linarith [h.powBd9]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end
end
end
end
