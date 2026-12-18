import Conjectures.Goldbach.AlreadSlopeTwo.SuccessiveDistances
import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits2
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds3
import Conjectures.Goldbach.AlreadSlopeTwo.IdealNorms
import Conjectures.Goldbach.AlreadSlopeTwo.RankComparison2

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

/-! 分解理想的绝对范数，比较有限素位的对数和与无穷位的大小。 从素数集合的最小元和对数界出发，控制约化产生的误差。 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 -/

section -- P.M69479
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA in
/-- 逐步推得关于SubIffFamCond_3的断言。 -/ theorem Arithmetic.AbsCast.filterUpwardsIsRat (a : ℕ) : Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ 0 a 0 := by
  filter_upwards [Arithmetic.AbsCast.subIff6] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [hs.t]) (by simp), EvalGtNcard.filterH (hs.valPos4 a).le fun p E hE => ?_⟩
  have red : A.reduceFil p.1 0 = 0 := iffEqZeroDist.1 ((resE2 p.1 0).2.trans valEqZero8)
  beta_reduce
  rw [red, (𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31, dist_self]
  exact (hs.valPos4 a).le
include h₀
/-- 选取 B 使 InitH d 𝒮 B G (s.erA a) (s.lam ^ c)。 -/ theorem Arithmetic.AbsCast.famZMod_3 {j a c : ℕ} (h : Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ j a c)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ 𝒮 : FamA A n C₀ s,
    ∃ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) := by
  filter_upwards [h, Arithmetic.AbsCast.coordBd n h₀] with s h elimSym_2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (elimSym_2 (ex n j) 0 (oneBound_19 n j)) (qBd _)
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨l, hl⟩ := iNotMem (s.logLeRk2 n C₀ (ex n j + 1)) (insert (coordIdx (s.logLeRk2 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
/-- 用线性估计证明 radius G ≤ 2。 -/ theorem Arithmetic.AbsCast.subIffFam
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_4 n h₀, Arithmetic.AbsCast.oneBd15 n,
    Arithmetic.AbsCast.valPos13 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := distBd15 (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
  rw [(resE2 p.1 G).2, (DenseD.coneIdMatIdEq _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
/-- 逐步推得与半径有关的存在性结论。 -/ theorem Arithmetic.AbsCast.submodMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 36 * k + 183 ≤ Arithmetic.AbsCast.srA.be) (hAddLeArith_3 : c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → MatDer s q → MatDer s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA 2 ∧ radius w ≤ 3 * radius z + s.lam * s.t / 5 + 20 ∧ EvalGtNcard (s.tiA 1) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e) := by
  obtain ⟨C₁, hAr2, hQ⟩ := Arithmetic.AbsCast.submodMatrixLeLam (n := n) hA h₀ k (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, hQ,
    Arithmetic.AbsCast.lamBd 1 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hs hQ hJA 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  clear hAddLeAr hAddLeArith_3 hAr2
  unfold MatDer at sq sq'
  have ht := hs.valPos5
  obtain ⟨w, hw, opTgt, sqrtLog_7, red⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, opTgt.trans (hs.powLeLeOneInvPosLe2 hk), sqrtLog_7.trans ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun _ h => h⟩
  · linarith [hs.lamBd10, hs.derivle hk, hs.oneLeLam k]
  · linarith [hs.lamBd7 (show c < c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega), hs.oneLeLam (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lamStrictBd]
/-- 选取 a 使 a = 3 * a' + 8。 -/ theorem Arithmetic.AbsCast.ackMem (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 3 * a' + 9 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.erA a') ∧ radius y ≤ s.t * s.lam)) := by
  obtain ⟨a₁, hAr2, hloc⟩ := Arithmetic.AbsCast.distLePolyIff n h₀ (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArBd, prodMulDistribHprod⟩ := Arithmetic.AbsCast.dLeIsRat hA h₀ 2 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArMvP, hQ⟩ := Arithmetic.AbsCast.submodMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, hloc, prodMulDistribHprod, hQ, Arithmetic.AbsCast.arithmeticBound_2 n h₀,
    Arithmetic.AbsCast.arithmeticSubIff_4 n h₀, Arithmetic.AbsCast.subIffFam (A := A) (n := n) h₀,
    Arithmetic.AbsCast.lamBd 1 (c + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 1 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs hloc prodMulDistribHprod hQ small hat sqrtLog_7 hJA one tiA 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP
  set ε := s.erA (a₁ + a' + 2)
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.mulLePow10]
  have hl1Aux : 100 * s.lam ≤ s.lam * s.t := by nlinarith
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

section -- P.M36861
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
open UFTopUnif
variable {A : AGG} {d : ArakDeg A} {R : UFTopUnif} {b C : ℕ} {Λ : ℝ → Finset ℝ} {ζ : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) R.n} {κ : ℝ}
/-- 在给定条件下推出 q (R.J i)。 -/ theorem filter3 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendstoFilter.eventually h
/-- 改写后证明 R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) 等条件。 -/ theorem powBoundAux_316 :
    ∀ᶠ p in R.filterPrimes, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.filterPrimesIffPrime]
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA _
  exact ⟨(R.prLePow h hJA).2.1, (R.prLePow h hJA).2.2.1⟩
/-- 逐步推得 R.J p.1 ≤ ((p.2 : ℕ) : ℝ)。 -/ theorem filterPrimes_6 : ∀ᶠ p in R.filterPrimes, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA
  exact (le_self_pow₀ hJA (by norm_num)).trans h.1
/-- 逐步推得关于p的断言。 -/ theorem filterPrimesSubringMembership (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.filterPrimes,
    SmOnePt (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) (srMem3 (R.J p.1) (Λ (R.J p.1))) (lePrimes b (R.J p.1)) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 hT)] with p subA h
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have := sumMem5 (𝒥 p.2 subA.1 subA.2) (lePrimes b (R.J p.1)) (valNonneg19 h.largeAux)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩
  rwa [← (hζ p.2 subA.1 subA.2).2] at this
/-- 以 ε * (lePrimes b J : ℝ) ^ 2 为上界。 -/ theorem subringMembershipLePow (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → srMem J * (R.n * zilberHeights J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (lePrimes b J : ℝ) ^ 2 / P ≤
      ε * (lePrimes b J : ℝ) ^ 2 := by
  have small := (tendstoSubringMembership.mul (hκ.const_mul (R.n : ℝ))).add ((tendstoGtLog_17 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le hJA P hP
  have lam := oneLePowLogBoundLe (b := b) h.largeAux
  have ht := h.largeAux
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (hJA.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ (by positivity)]
  linarith
/-- 逐步推得关于乘方的断言。 -/ theorem filterPrimes_5 (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (hNeA : α ≠ γ)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
      Ar5 (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (lePrimes b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := addLeCard_6 hNeA a ha k
  filter_upwards [powBoundAux_316, filterPrimes_6, R.tendstoFilterPrimes.eventually (filter3 (hT.and ((subringMembershipLePow hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p subA hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have main := hc p.2 _ _ _ (𝒥 p.2 subA.1 subA.2) (lePrimes b (R.J p.1)) (hζ _ _ _).1 (valNonneg19 h.largeAux).1
    (valNonneg19 h.largeAux).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 subA.1 subA.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)
/-- 构造满足模整数环条件的 E。 -/ theorem zModLePow_3 {z : ℕ → ℝ} (hz : R.FilterLogCond z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, LocU fun ω α => E p α ω) ∧
      ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (ResGeo.sm60 (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E valE2 hE using fun p : ℕ × Nat.Primes => zLeExp (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, valE2, ?_⟩
  have power : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logA17 p.1) :=
    IdxDiscrete.powLeExp_9 (R := { R with n := R.n + 1 })
  filter_upwards [power, powBoundAux_316, R.tendstoFilterPrimes.eventually (hz.1.and (hz.valNonneg3.and
    (filter3 (eventually_ge_atTop 2))))] with p hp subA ⟨low, h₀, hJA⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans subA.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr
/-- 逐步推得 f =o[l] fun x => (lePrimes b (J x) : ℝ)。 -/ theorem fEq_30 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hJA : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) : f =o[l] fun x => (lePrimes b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendstoGtLog_14.comp hJA).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, hJA.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le logBd17 (pow_nonneg (Real.log_nonneg one) b) hε.le)
/-- 用线性估计证明 t ^ 2 ≤ t⁻¹ * t ^ b。 -/ theorem powBoundAux_789 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb
/-- 以 10 * t⁻¹ * t ^ b 为上界。 -/ theorem powBoundAux_856 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [powBoundAux_789 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]
section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : smVarieties} {y : ℕ → A.M.F} {suppLeLog : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}
/-- 分情况证明 β, (∀ i, p i (f i)) 等条件。 -/ theorem matE54 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (elimEtaleLam : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (elimEtaleLam i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩
/-- 构造满足对数条件的 y。 -/ theorem existsErrPrimes (hA : d.NumMap c) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) (hz : R.FilterLogCond z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (suppLeLog : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0) (y i) (suppLeLog i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := matE54 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.IsFinGenerated x.1 ∧ BinFm.IntStep x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .aevalIff, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩) (by
    filter_upwards [filter3 hT, hz.1, high, hz.valNonneg3, filter3 (eventually_ge_atTop 0),
      filter3 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ hJA hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logA17, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.largeAux])).trans low
    obtain ⟨y, suppLeLog, err, hy⟩ := h.exErrLog hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le hJA)) (ResGeo.sm83 hJA h₀ 0)
    exact ⟨(y, suppLeLog, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩
/-- 清除分母后证明与对数有关的存在性结论。 -/ theorem exceptionalLeHt (hc : 0 ≤ c) (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.FilterLogCond z) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (suppLeLog i) (err i)) : ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.logLeRk2 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes, d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendstoFilter).mul hz.tendstoGtTop5
  have powLeAdd := (((tendstoGtLog_17 (2 + b + C)).const_mul 2).add
    ((tendstoGtLog_17 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendstoFilter
  have both := main.add powLeAdd
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, filter3 (Real.tendsto_log_atTop.eventually_ge_atTop 3), filter3 (eventually_gt_atTop 0)]
    with i hi ht hJA T
  refine (hi.height T).trans ?_
  have lam := oneLePowLogBoundLe (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (lePrimes b (R.J i) : ℝ)
  have sumSm2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl sumSm2).trans_eq ?_
  field_simp
  ring
/-- 清除分母后证明距离的等式。 -/ theorem distEq_20 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (suppLeLog i) (err i))
    (polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)} (valE2 : ∀ p, LocU fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendstoGtLog_14.comp R.tendstoFilter).pow 3).const_mul 2
  have good : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∉ suppLeLog p.1 :=
    R.filterPrimesIffPrime.2 ((R.tendstoIffSqueezeZeroNotMem suppLeLog _ share (h.mono fun i hi => hi.hCardLeLog)).mono fun _ hp _ => hp)
  refine fEq_30 (R.tendstoFilter.comp R.tendstoFilterPrimes) ?_
  filter_upwards [good, hat, powBoundAux_316, R.powBoundAux_58 err (h.mono fun i hi => hi.valueNonneg_13) polyMvP2,
    R.tendstoFilterPrimes.eventually (h.and (filter3 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((logLePow_6 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat subA small ⟨sum, ht, range, hJA⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 subA.1 subA.2 good _ (valE2 p) hat).trans (powBoundAux_856 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.valueNonneg_13 p.2
        gcongr
    _ = 1 := by field_simp
/-- 选取 L 使 R.MesUnif L z。 -/ theorem exliftA (hA : d.NumMap c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.FilterLogCond z) (j : Fin R.n) :
    ∃ (L : smVarieties) (y : ℕ → A.M.F) (E : _), R.MesUnif L z ∧ IntLog d R (fun i => lePrimes b (R.J i)) y ∧
      ultralimit R.U (fun i => d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logLeRk2 z ∧ R.FilterPrimesPrimes (fun _ : Unit => L) E ∧
      (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
        fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have largeAux := filter3 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, suppLeLog, err, fin, sum⟩ := existsErrPrimes hA hT hz j
  obtain ⟨g, lim, bound⟩ := exceptionalLeHt hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.logLeRk2 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (lePrimes b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [largeAux, filter3 (eventually_gt_atTop 0)] with i ht hJA
    exact mul_pos (pow_pos (one_pos.trans_le (oneLePowLogBoundLe ht)) 2) hJA
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have hPowEqBy_674 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.valNonneg4 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, largeAux, filter3 (eventually_ge_atTop K), filter3 (eventually_ge_atTop 1),
      filter3 (logLePow_6 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ hJA lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (lePrimes b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (logBound_87 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.valNonneg4 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
  obtain ⟨E, valE2, hat⟩ := zModLePow_3 hz
  refine ⟨fun i => ResGeo.sm60 (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendstoTendstoGt R.U hPowEqBy_674) lim height, ⟨.of_forall valE2, ?_⟩, distEq_20 hb sum polyMvP2 valE2 hat⟩
  · exact monoValueNonneg_4 (fun i => loc9 _) hz
      (zeroGt.mono' (.of_forall fun _ => valNonneg27 _ _) (hz.valNonneg3.mono fun _ => mesNonpos))
  · refine .of_bound' ?_
    filter_upwards [largeAux, filter3 (logLePow_6 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine fEq_30 R.tendstoFilter ?_
    filter_upwards [sum, largeAux] with i hi ht
    linarith [hi.mean, powBoundAux_789 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [hPowEqBy_674, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine IdxDiscrete.fEq_5 (isBigO_refl _ _) (fun _ => IdxDiscrete.valNonneg6 _) ?_
    filter_upwards [hat, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p hp hJA
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJA) (by norm_num))
end Lift
end APF.Ultralimits.BddDeg
end
end

section -- P.M95714
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits RMA
/-- 求出 Ultralimits.eNNRealLeMetric n κ a 的等价表达式。 -/
theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Ultralimits.eNNRealLeMetric n κ a = Ultralimits.eNNRealLeMetric n 1 a * κ := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, mul_one]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 求出 radius (ζ E a) ^ 2 的等价表达式。 -/ theorem zetaEqMul {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SmOnePt ζ κ κ₁ l) {E : σ → MSS → ZMod (p ^ n)}
    (hE : LocU fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) : radius (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * cardEqT σ n 1 x y * a y) * κ := by
  rw [← matEqPow, h.gram E a a hE]
  simp only [Finset.sum_mul, IsBigAsymptotics.ofApplyEqRange σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
/-- 逐步推得和的等式。 -/ theorem addGt_67 {ζ ζ' : BotCases W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNeA : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (opTgt : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ E a) ≤ r)
    (h : Ar5 ζ κ α γ a k e) :
    Ar5 ζ' κ' α γ a k (e + (Ultralimits.eNNRealLeMetric n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, LocU fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombToNNRealThry.updateGt hE hNeA isUnit_one (N v)
  have test := CombToNNRealThry.updateGt hE hNeA hβ χ
  have inj : Function.Injective fun v => oneCl (zMod32 (N v)) := CombToNNRealThry.injGtMod.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (opTgt E hE)
  have hr : 0 ≤ r := (valNN _).trans (size E hE)
  have logGt_2 : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ' E a) ≤ radius (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [opTgt E hE, show dist (ζ E a) 0 = radius (ζ E a) from rfl])
  obtain ⟨evalBd, bound⟩ := distBd22 p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  have hEvalBdE := evalBd.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (opTgt _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hEvalBdE bound'
  set h := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set h' := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : cPair h w - cPair h w' ≤ k * r * δ := (matLeDist h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ opTgt _ test) dist_nonneg (by positivity))
  have second : cPair w' h - cPair w' h' ≤ (r + δ) * (k * δ) := (matLeDist w' h h').trans
    (mul_le_mul ((logGt_2 _ test).trans (by linarith [size _ test])) hEvalBdE dist_nonneg (by positivity))
  have square : radius (ζ' E a) ^ 2 ≤ radius (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (valNN _) (logGt_2 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [matE w' h, matE w' h'] at second
  rw [matEqRange n κ, matEqRange n κ] at main
  rw [matEqRange n κ', matEqRange n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime
variable {R : UFTopUnif} (S : IndepH R) {ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n}
/-- 限制 dist (ζ p E a) (S.ζ p E a) 的上界。 -/ abbrev resFilterPrimes (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) → dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1
/-- 选取 c 使 radius (S.ζ p E a) ≤ c * S.lam p.1。 -/
theorem lamBound_41 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterPrimes,
    ∀ E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n), (LocU fun ω α => E α ω) → radius (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul g).eventually_le_const (lt_add_one _), S.lam3,
    IsBigAsymptotics.lamStrictBd (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← zetaEqMul hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)
variable {S}
/-- 用多项式估计证明关于多项式的断言。 -/
theorem filterPrimesLam {mvPolynomialIff : ℕ → ℝ} (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (opTgt : resFilterPrimes S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNeA : α ≠ γ) (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterPrimes, Ar5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := lamBound_41 S a
  set t := ∑ q, (a q : ℝ)
  set m := Ultralimits.eNNRealLeMetric R.n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric R.n 1 fun j => a (γ, j)
  have analyticAtEqEval : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const analyticAtEqEval).and self_mem_nhdsWithin).exists
  have logA := ((S.hTendstoGtLam.sub lim).const_mul m).comp R.tendstoFilterPrimes
  rw [sub_self, mul_zero] at logA
  filter_upwards [S.rangeAux_3 α γ a k _ hNeA ha analyticAtEqEval, opTgt x hx, size, logA.eventually_le_const analyticAtEqEval, IsBigAsymptotics.lamStrictBd (S := S)]
    with p toLexE opTgt size logA pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (addGt_67 hNeA (fun E => opTgt E a) size toLexE E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at logA
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]
/-- 改写后证明距离的等式。 -/ theorem distEqFilterPrimes_2 (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [opTgt ε hε, hE] with p opTgt hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (opTgt (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp
/-- 逐步推得距离的等式。 -/ theorem distEqFilterPrimes (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (distEqFilterPrimes_2 opTgt hE j))
end APF.PPM.SideWindows
end
end

section -- P.M92926
open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.F
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 以 aeval ![X 0 - C j * X 1, X 1] G 定义此量。 -/ def mvPDvdEval {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G
/-- 用乘方定义 arithmeticAux_8。 -/ def arithmeticAux_8 (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + arithmeticAbelianHeights_7 d
/-- 将 num、den 等组织成一组数据。 -/ structure NumFieldNumDenBetaData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  integerAux_8 : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  corollariesAux_36 : ℤ
  sumSm2 : 𝓞 F
  inlInr_9 : 𝓞 F
  inlInr_12 : 𝓞 F
  integerAux_9 : ℤ
  rangeAux_26 : 𝓞 F
  polynomialAux_61 : Polynomial (𝓞 F)
  polynomialAux_57 : Polynomial (𝓞 F)
namespace NumFieldNumDenBetaData
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 以 mvPDvdEval (R.shift : 𝓞 F) G 定义此量。 -/
def natDeg (R : NumFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := mvPDvdEval (R.shift : 𝓞 F) G
/-- 以 rangeCoeff (R.natDeg G) R.num R.den 定义此量。 -/
def valueAux (R : NumFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := rangeCoeff (R.natDeg G) R.num R.den
/-- 以 ∏ j, R.part j ^ (ex r j - 1) 定义此量。 -/ def mvP4 (R : NumFieldNumDenBetaData F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)
/-- 将 specEq_10、opTgt 等组织成一组数据。 -/ structure ValH (R : NumFieldNumDenBetaData F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  specEq_10 : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  opTgt : R.zeta * R.beta = R.integerAux_8
  split : (R.corollariesAux_36 : 𝓞 F) * R.valueAux G = (∏ j, R.part j ^ ex r j) * R.sumSm2
  norm2 : R.inlInr_9 * R.num + R.inlInr_12 * R.den = R.integerAux_9
  metricStrictBound : R.polynomialAux_61 * polynomialAux_7 (R.natDeg G) + R.polynomialAux_57 * Polynomial.derivative (polynomialAux_7 (R.natDeg G)) =
    Polynomial.C R.rangeAux_26
  denNeZero : R.den ≠ 0
  iffBasicOpen : R.valueAux G ≠ 0
  hRangeDistinct : R.integerAux_8 ≠ 0 ∧ R.corollariesAux_36 ≠ 0 ∧ R.integerAux_9 ≠ 0 ∧ R.rangeAux_26 ≠ 0
  coeffNeZero_4 : rangeCoeff (R.natDeg G) 0 1 ≠ 0
  evalNe2 : (R.natDeg G).IsHomogeneous q
  coeff : ∀ i, varLocalHeight ((R.natDeg G).coeff i) ≤ B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  hRangeBound : varLocalHeight R.rangeAux_26 ≤ 8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  infinitePlaceAbcStatement : ∀ w : InfinitePlace F, AbcStatement.ht ((a : F) / b) - Module.finrank ℚ F * logDiscr F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  hNumLeAbcStatement : varLocalHeight R.num ≤ AbcStatement.ht ((a : F) / b) + logDiscr F + Real.log (Module.finrank ℚ F + q + 1)
  hDenLeAbcStatement : varLocalHeight R.den ≤ AbcStatement.ht ((a : F) / b) + logDiscr F
  hLogLeFinrank : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * logDiscr F
  algebraMapAux_17 : Real.log |(R.integerAux_8 : ℝ)| ≤ Module.finrank ℚ F * logDiscr F
  hValueLeNormFinrank : varLocalHeight (R.valueAux G * R.zeta ^ r) ≤ logNorm (R.valueAux G) / Module.finrank ℚ F + r * logDiscr F
  hBetaLeValue : varLocalHeight R.beta ≤ (varLocalHeight (R.valueAux G) - logNorm (R.valueAux G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * logDiscr F
  hLogLeFinrank_2 : Real.log |(R.corollariesAux_36 : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * logDiscr F
  finiteIndexAux_7 : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    varLocalHeight (∏ j, R.part j ^ k j) ≤ varLocalHeight (R.valueAux G) + (r : ℝ) ^ 4 * logDiscr F
  hNormFinrankBound : (1 - 2 / (r : ℝ)) * logNorm (R.valueAux G) - uniqueFactorMonoidAux (Ideal.span {R.valueAux G}) ≤ logNorm R.mvP4
  radical : uniqueFactorMonoidAux (Ideal.span {R.valueAux G}) ≤
    Module.finrank ℚ F * heightOneSpectrumIntVal q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  hLogBound_24 : Real.log |(R.integerAux_9 : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + arithmeticAbelianHeights_7 (Module.finrank ℚ F) * logDiscr F
  hInlInrLeFinrank : varLocalHeight R.inlInr_9 ≤ Module.finrank ℚ F * varLocalHeight R.den + arithmeticAbelianHeights_7 (Module.finrank ℚ F) * logDiscr F
/-- 用乘方定义 encodeBd。 -/ def encodeBd (R : NumFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : IhCases r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.valueAux G * R.zeta ^ r, R.zeta, R.sumSm2, R.num ^ K' * R.mvP4, R.inlInr_9, R.inlInr_12] R.part
/-- 用积定义 rangeCoeffRange。 -/
def rangeCoeffRange (R : NumFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := rangeCoeff (R.natDeg G) 0 1 * R.rangeAux_26
end NumFieldNumDenBetaData
end Arithmetic.BinaryForms
end
end

section -- P.M99866
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F
/-- 规定绝对范数所需满足的全称条件。 -/ def NumFieldFinrankCond_40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * AbcStatement.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))
/-- 要求存在满足绝对范数条件的 a₁、μ。 -/ def NumFieldInfinitePlaceCond_21 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧ (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ AbcStatement.ht ((a : F) / b) + logDiscr F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * logDiscr F
/-- 要求以 Real.log (max (w (x : F)) (w (y : F))) 为上界。 -/ def NumFieldInfinitePlaceCond_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ AbcStatement.ht ((x : F) / y) + logDiscr F) →
  ∀ w : InfinitePlace F, AbcStatement.ht ((x : F) / y) - finrank ℚ F * logDiscr F ≤ Real.log (max (w (x : F)) (w (y : F)))
/-- 要求存在 j 使 j ≤ finrank ℚ F + q。 -/ def NumFieldMvPolyCond_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ rangeCoeff G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))
/-- 规定多元多项式所需满足的全称条件。 -/ def MvPolyIsHomogCond_17 : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (mvPDvdEval j G).IsHomogeneous q) ∧ (∀ x y : R, rangeCoeff (mvPDvdEval j G) (x + j * y) y = rangeCoeff G x y) ∧
  rangeCoeff (mvPDvdEval j G) 0 1 = rangeCoeff G (-j) 1 ∧ (∀ (S : Type) [CommRing S] (f : R →+* S), map f (mvPDvdEval j G) = mvPDvdEval (f j) (map f G)) ∧
  mvPDvdEval (-j) (mvPDvdEval j G) = G
/-- 要求 (mvPDvdEval j G) 的无平方因子性。 -/ def MvPolySquarefreeCond : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (mvPDvdEval j G)
/-- 规定对数所需满足的全称条件。 -/ def NumFieldMvPolyCond_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) →
    ∀ i, varLocalHeight ((mvPDvdEval (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)
/-- 规定多元多项式所需满足的全称条件。 -/ def MvPolyIsHomogCond_21 : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (polynomialAux_7 G).coeff i = if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), polynomialAux_7 (map f G) = (polynomialAux_7 G).map f
/-- 要求 (polynomialAux_7 G).natDegree = q 等条件。 -/ def CharZeroMvPolyCond_23 : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → rangeCoeff G 0 1 ≠ 0 → (polynomialAux_7 G).natDegree = q ∧ (polynomialAux_7 G).Separable
/-- 要求存在 wittVectorSubfield_16 使 wittVectorSubfield_16 ≠ 0。 -/
def NumFieldPolyCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, varLocalHeight (f.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C wittVectorSubfield_16 ∧
      varLocalHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)
/-- 要求存在满足维数条件的 ζ、α。 -/ def NumFieldLogCond_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧
    varLocalHeight (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * logDiscr F ∧
    varLocalHeight α ≤ (varLocalHeight y - logNorm y / finrank ℚ F) / r + finrank ℚ F * logDiscr F
/-- 规定绝对范数所需满足的全称条件。 -/ def NumFieldMvPolyCond_23 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → rangeCoeff G x y ≠ 0 → uniqueFactorMonoidAux (Ideal.span {rangeCoeff G x y}) ≤
      finrank ℚ F * heightOneSpectrumIntVal q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)
/-- 规定 heightOneSpectrumIntVal q G a₁ μ 的等价表达式。 -/
def NumFieldMvPolyCond_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a → heightOneSpectrumIntVal q G a₁ μ = heightOneSpectrumIntVal q G a b
/-- 要求左端表达式等于 heightOneSpectrumIntVal q G x y。 -/
def NumFieldMvPolyCond_28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), heightOneSpectrumIntVal q (mvPDvdEval (j : 𝓞 F) G) (x + j * y) y = heightOneSpectrumIntVal q G x y
/-- 限制 varLocalHeight (rangeCoeff G x y) 的上界。 -/
def NumFieldMvPolyCond_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) →
    varLocalHeight (rangeCoeff G x y) ≤ B + Real.log (q + 1) + q * max (varLocalHeight x) (varLocalHeight y)
/-- 要求满足 NumFieldFinrankCond_40。 -/ def ArithCond_86 : Prop := NumFieldFinrankCond_62 → NumFieldFinrankCond_40
/-- 要求满足 NumFieldInfinitePlaceCond_21。 -/ def ArithCond_376 : Prop := NumFieldIdealCond_8 → NumFieldFinrankCond_40 → NumFieldInfinitePlaceCond_21
/-- 要求满足 NumFieldInfinitePlaceCond_33。 -/ def ArithCond_368 : Prop := NumFieldFinrankCond_40 → NumFieldInfinitePlaceCond_33
/-- 要求满足 MvPolySquarefreeCond。 -/ def ArithCond_184 : Prop := MvPolyIsHomogCond_17 → MvPolySquarefreeCond
/-- 要求满足 NumFieldLogCond_27。 -/ def ArithCond_390 : Prop := NumFieldIdealCond_8 → MaxDerivationCond → NumFieldLogCond_27
/-- 要求满足 NumFieldMvPolyCond_28。 -/ def ArithCond_166 : Prop := MvPolyIsHomogCond_17 → NumFieldMvPolyCond_28
end Arithmetic.BinaryForms
end
end

section -- P.M12761
noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module Arithmetic.modularCard Arithmetic.F
namespace ArithCond_86
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明左端表达式等于 logNorm y。 -/ theorem infinitePlaceEqLog (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = logNorm y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
omit [NumberField F] in
/-- 改写后证明左端表达式等于 Real.log (max (w x) (w y))。 -/ theorem logEq_144 (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀, mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]
end ArithCond_86
open ArithCond_86 in
/-- 改写后证明条件 ArithCond_86。 -/ theorem hySumAddDistrib : ArithCond_86 := by
  intro hunitAux_7 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [hunitAux_7 F x y hy, ← infinitePlaceEqLog y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, logEq_144 w _ _ hy']
end Arithmetic.BinaryForms
end
end

section -- P.M77124
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 用线性估计证明乘方的比较关系。 -/ theorem powLeMul_68 (x : ℤ) : ∀ n : ℕ, intHt (x ^ n) ≤ n * intHt x
  | 0 => by simp [intHt]
  | n + 1 => by
    rw [pow_succ]
    have h1 := arithmeticBound (x ^ n) x
    have h2 := powLeMul_68 x n
    push_cast
    linarith
/-- 改写后证明 intHt n = Real.log |(n : ℝ)|。 -/ theorem logEq_243 (n : ℤ) (hn : n ≠ 0) : intHt n = Real.log |(n : ℝ)| := by
  unfold intHt
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn
/-- 分情况证明 1 ≤ ex r j。 -/ theorem oneBound_378 (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega
set_option maxHeartbeats 1000000 in
/-- 分情况证明条件 FinrankCond_9。 -/ theorem gcdIdealMembership : FinrankCond_9 := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, toAffPt, boundedDegreePolynomial, bbA, hGcdIdealMembership, gcd, idealMem, ⟨hSingleEq_21, hSingleEq_24, hSingleEq_22⟩, ⟨oneLeNorm, hTuple, hHouse_14⟩, ⟨semiconjByMatrix, subgroupSubmodSubgroup, hSubmod_17⟩,
    ⟨lintAux_6, lintAux_4, lintAux_5⟩, ⟨lintAux, lintAux_3, lintAux_2⟩, hLogBound_16, hFinrankBound⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, hsbAux, hM0Aux⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := fun x y => (hL F x y).1
  have andMono_3 : ∀ x y : 𝓞 F, varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := fun x y => (hL F x y).2.1
  have negNeZeroPowEq : ∀ x : 𝓞 F, varLocalHeight (-x) = varLocalHeight x := fun x => (hL F x 0).2.2.1
  have hLint_4 : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => (hL F x 0).2.2.2.1
  have lDvdF : ∀ x y : 𝓞 F, y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have hNormFinrankEq_5 : ∀ x : 𝓞 F, x ≠ 0 → logNorm x ≤ (finrank ℚ F : ℝ) * varLocalHeight x := fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, varLocalHeight (x - y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := fun x y => by
    have := andMono_3 x (-y)
    rw [negNeZeroPowEq y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL1Aux : 1 ≤ logDiscr F := oneBound_5 F
  have hr2Aux : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold arithmeticAbelianHeights_7; push_cast; ring
  have hcF : ((arithmeticAux_18 (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((arithmeticAbelianHeights_7 (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold arithmeticAux_18; push_cast; ring
  set L : ℝ := logDiscr F with hlength
  set H : ℝ := AbcStatement.ht X with hHH
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have hd0Aux : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have hL0Aux : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hr3Aux : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left hr3Aux hr0
      _ = r ^ 4 := by ring
  have hPowEq_580 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have hD3EqAdd : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have hE1 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have hFinrankEqMulNonneg_5 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg hd0Aux hPowEq_580
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right hr4 hd0Aux
  have tof : ∀ c : ℝ, c ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc hL0Aux
  have hEvalEqBy : 1 * L ≤ T := tof 1 (by linarith)
  have hFinrankEqTof_3 : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have matrixAux_462 : (r : ℝ) * L ≤ T := tof r (by linarith)
  have hFinrankEqTof_2 : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have hPowEqTof : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have hFinrankEqTof : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have hFinrankEqTof_4 : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * L ≤ T := tof (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) (by linarith)
  have algebraMapAux_150 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right hd0Aux hL1Aux
  have t1 : 1 ≤ T := by linarith
  have hFinrankEq_70 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have pSL : 0 ≤ T := by linarith
  have hmarkedImpl : 100 * T ≤ H := by
    have : 100 * T = ((arithmeticAux_18 (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have hFinrankEqBy_31 : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) hd0Aux
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have isIntegralAux_187 : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have hFinrankEqLeMulOfOneLeLeft : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left pSL hd
  have hd1Aux : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have hFinrankEqMulNonneg_6 : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg hd0Aux H0
  have hFinrankEqMulNonneg_4 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg hd0Aux pSL
  have hla : varLocalHeight R.a ≤ H + 6 * T := by linarith
  have hlc : varLocalHeight R.c ≤ H + 6 * T := by linarith
  have hlb : varLocalHeight (R.c - R.a) ≤ H + 6 * T := by linarith
  have hMulEqLogEq : intHt R.M₀ ≤ 2 * T := by rw [logEq_243 _ hM0Aux]; linarith
  have powMemS : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → intHt (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := powLeMul_68 s r
    rw [logEq_243 _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have hMulBoundEq_7 : intHt (R.mulBd ^ r) ≤ T := powMemS _ hsa lintAux_6
  have hPowEq_304 : intHt (R.constantCoeffEqAdd ^ r) ≤ T := powMemS _ hsbAux lintAux
  have existsIsUnitFactorial_2 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → intHt s ≤ T := fun s hs h1 => by
    rw [logEq_243 _ hs]; linarith
  have hLint_3 : intHt R.sumLeMul ≤ T := existsIsUnitFactorial_2 _ hna hSingleEq_21
  have hLint : intHt R.nb ≤ T := existsIsUnitFactorial_2 _ hnb oneLeNorm
  have hLint_2 : intHt R.notBallCountable ≤ T := existsIsUnitFactorial_2 _ hnc semiconjByMatrix
  have pm := arithmeticBound
  have hMulEqBy_188 : intHt R.M₁ ≤ 5 * T := by
    unfold NumFieldMvPolyRelInfinite.M₁
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb) R.notBallCountable
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul) R.nb
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r) R.sumLeMul
    have := pm (R.mulBd ^ r) (R.constantCoeffEqAdd ^ r)
    linarith
  have hIntValEqZeroLtIff : intHt R.μ ≤ 7 * T := by
    unfold NumFieldMvPolyRelInfinite.μ; have := pm R.M₀ R.M₁; linarith
  have zeroLocusGt : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
  have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
  have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = R.W * R.c₂ := R.polynomialEqMvPolynomial
  have mulBoundAux_3 : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.mulBoundAux_3
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hna) ha (by rw [singleIdentity, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hnb) hb (by rw [evalIdentity, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hnc) hc0 (by rw [polynomialEqMvPolynomial, h0, zero_mul])
  have hUBound : varLocalHeight R.U ≤ H + 7 * T := by
    have : varLocalHeight R.U ≤ varLocalHeight R.a + (r : ℝ) ^ 4 * L := hSingleEq_24 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have locFinrankCondition : varLocalHeight R.V ≤ H + 7 * T := by
    have : varLocalHeight R.V ≤ varLocalHeight (R.c - R.a) + (r : ℝ) ^ 4 * L := hTuple (fun j => ex r j) (fun j => le_rfl)
    linarith
  have liftAux : varLocalHeight R.W ≤ H + 7 * T := by
    have : varLocalHeight R.W ≤ varLocalHeight R.c + (r : ℝ) ^ 4 * L := subgroupSubmodSubgroup (fun j => ex r j) (fun j => le_rfl)
    linarith
  have hLint_5 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * L) →
      varLocalHeight y ≤ H + 6 * T → varLocalHeight (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have lieSubalgebraLieSpan : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * L) →
      varLocalHeight y ≤ H + 6 * T → ∀ j, varLocalHeight (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact oneBound_378 r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have hPowEqBy_627 : varLocalHeight (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm R.a / (finrank ℚ F : ℝ) ≤ varLocalHeight R.a := by
      rw [div_le_iff₀ (by linarith)]; have := hNormFinrankEq_5 R.a ha; linarith
    linarith
  have hPowEqBy_661 : varLocalHeight ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm (R.c - R.a) / (finrank ℚ F : ℝ) ≤ varLocalHeight (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := hNormFinrankEq_5 _ hb; linarith
    linarith
  have xMemDetLog_2 : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) hr2Aux
    linarith
  have hCoeffGtEqBy : varLocalHeight (totalDegreeMul R LtA.coeffGt) ≤ H / r + 4 * T := by
    show varLocalHeight R.α ≤ _
    have h1 : varLocalHeight R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := xMemDetLog_2 (6 * T) (by linarith)
    linarith
  have hEquivPermEqBy_4 : varLocalHeight (totalDegreeMul R LtA.equivPerm_2) ≤ H / r + 4 * T := by
    show varLocalHeight R.β ≤ _
    have h1 : varLocalHeight (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := xMemDetLog_2 (6 * T) (by linarith)
    linarith
  have aEqZero_15 : varLocalHeight (totalDegreeMul R LtA.aevalEqCoeff) ≤ H + 18 * T := by
    have e : totalDegreeMul R LtA.aevalEqCoeff = ((R.μ * (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold NumFieldMvPolyRelInfinite.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable)) * singleIdentity
    rw [e]
    have h1 := lmul ((R.μ * (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul)
    have := pm (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable) R.sumLeMul
    have := pm (R.constantCoeffEqAdd ^ r * R.nb) R.notBallCountable
    have := pm (R.constantCoeffEqAdd ^ r) R.nb
    linarith
  have mulMemMvPoly : varLocalHeight (totalDegreeMul R LtA.b0A) ≤ H + 18 * T := by
    have e : totalDegreeMul R LtA.b0A = ((R.μ * (R.mulBd ^ r * R.sumLeMul * R.notBallCountable * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold NumFieldMvPolyRelInfinite.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.mulBd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable)) * evalIdentity
    rw [e]
    have h1 := lmul ((R.μ * (R.mulBd ^ r * R.sumLeMul * R.notBallCountable * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.mulBd ^ r * R.sumLeMul * R.notBallCountable * R.nb)
    have := pm (R.mulBd ^ r * R.sumLeMul * R.notBallCountable) R.nb
    have := pm (R.mulBd ^ r * R.sumLeMul) R.notBallCountable
    have := pm (R.mulBd ^ r) R.sumLeMul
    linarith
  have hAddEq_370 : ∀ y : 𝓞 F, varLocalHeight y ≤ H + 6 * T → varLocalHeight ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have submoduleSubfield_3 : varLocalHeight (totalDegreeMul R LtA.a) ≤ H + 18 * T := hAddEq_370 _ hla
  have li56 : varLocalHeight (totalDegreeMul R LtA.b) ≤ H + 18 * T := hAddEq_370 _ hlb
  have hLinearMapEqInfLeLeft : varLocalHeight (totalDegreeMul R LtA.c) ≤ H + 18 * T := hAddEq_370 _ hlc
  have lm : varLocalHeight (totalDegreeMul R LtA.m) ≤ 14 * T := by
    show varLocalHeight ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have triMem : varLocalHeight (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.sumLeMul : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * singleIdentity
    have h1 := lDvdF (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.sumLeMul : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left hUBound hd1Aux
    linarith
  have sizedSubring : varLocalHeight (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * evalIdentity
    have h1 := lDvdF (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left locFinrankCondition hd1Aux
    linarith
  have hFinrankEqBy_32 : varLocalHeight R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.notBallCountable : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * polynomialEqMvPolynomial
    have h1 := lDvdF R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.notBallCountable : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left liftAux hd1Aux
    linarith
  have existsUnivFilter : varLocalHeight R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold NumFieldMvPolyRelInfinite.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.constantCoeffEqAdd ^ r * R.nb) R.notBallCountable
    have := pm (R.constantCoeffEqAdd ^ r) R.nb
    linarith
  have lb1 : varLocalHeight R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.mulBd ^ r * R.sumLeMul * R.notBallCountable : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold NumFieldMvPolyRelInfinite.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.mulBd ^ r * R.sumLeMul * R.notBallCountable : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.mulBd ^ r * R.sumLeMul) R.notBallCountable
    have := pm (R.mulBd ^ r) R.sumLeMul
    linarith
  have submodEqComap : varLocalHeight R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold NumFieldMvPolyRelInfinite.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul) R.nb
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r) R.sumLeMul
    have := pm (R.mulBd ^ r) (R.constantCoeffEqAdd ^ r)
    linarith
  have hFinrankEqBy_36 : varLocalHeight R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc hd0Aux
    linarith only [hFinrankBound, h1, hFinrankEqTof_4, hFinrankEqLeMulOfOneLeLeft]
  have tendstoGtAtTop_10 : varLocalHeight R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination mulBoundAux_3
    have h1 := lDvdF R.t₀ R.c hc0
    rw [e] at h1
    have h2 := andMono_3 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, negNeZeroPowEq] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (intHt R.M₀) (varLocalHeight (R.s₀ * R.a)) ≤ intHt R.M₀ + varLocalHeight (R.s₀ * R.a) :=
      max_le (by linarith [hLint_4 (R.s₀ * R.a)]) (by linarith [valNonneg15 R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc hd1Aux
    linarith
  have mvPolyEqRange : varLocalHeight (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := andMono_3 R.s₀ R.t₀
    have h2 : max (varLocalHeight R.s₀) (varLocalHeight R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) tendstoGtAtTop_10
    linarith
  have hAddEqBy_178 : varLocalHeight (totalDegreeMul R LtA.maxLeRange) ≤ 3 * H + 21 * T := by
    show varLocalHeight R.φ ≤ _
    unfold NumFieldMvPolyRelInfinite.φ
    have h1 := hLint_5 R.arithmeticActionDistBound R.a hSingleEq_24 hla
    have h2 := hLint_5 R.ub (R.c - R.a) hTuple hlb
    have h3 := hLint_5 R.submodAux_54 R.c subgroupSubmodSubgroup hlc
    have := lmul ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.submodAux_54 j ^ (ex r j - 1))
    have := lmul (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have hFinrankEqBy_19 : varLocalHeight (totalDegreeMul R (LtA.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have hFinrankEqBy_44 : varLocalHeight (totalDegreeMul R (LtA.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have hFinrankEqBy_43 : varLocalHeight (totalDegreeMul R (LtA.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (varLocalHeight (R.t₀ * R.b₁ * R.a₁)) (varLocalHeight ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have hLint_6 := lieSubalgebraLieSpan R.arithmeticActionDistBound R.a hSingleEq_24 hla
  have lub := lieSubalgebraLieSpan R.ub (R.c - R.a) hTuple hlb
  have hSubmodEq_127 := lieSubalgebraLieSpan R.submodAux_54 R.c subgroupSubmodSubgroup hlc
  have coeff100 : H / r ≤ H := div_le_self H0 (by linarith)
  have hFinrankEqMul : ((arithmeticAux_18 (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans hCoeffGtEqBy (by linarith)
      · exact le_trans hEquivPermEqBy_4 (by linarith)
      · exact le_trans aEqZero_15 (by linarith)
      · exact le_trans mulMemMvPoly (by linarith)
      · exact le_trans submoduleSubfield_3 (by linarith)
      · exact le_trans li56 (by linarith)
      · exact le_trans hLinearMapEqInfLeLeft (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (tendstoGtAtTop_10 : varLocalHeight (totalDegreeMul R LtA.s) ≤ _) (by linarith)
      · exact le_trans (mvPolyEqRange : varLocalHeight (totalDegreeMul R LtA.t) ≤ _) (by linarith)
      · exact le_trans hAddEqBy_178 (by linarith)
    · fin_cases i
      · exact le_trans hFinrankEqBy_19 (by linarith)
      · exact le_trans hFinrankEqBy_44 (by linarith)
      · exact le_trans hFinrankEqBy_43 (by linarith)
    · fin_cases v
      · exact le_trans (hLint_6 j : varLocalHeight (totalDegreeMul R (LtA.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : varLocalHeight (totalDegreeMul R (LtA.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (hSubmodEq_127 j : varLocalHeight (totalDegreeMul R (LtA.u 2 j)) ≤ _) (by linarith)
  · rw [hFinrankEqMul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [hFinrankEqMul]; linarith
  · rw [hFinrankEqMul]; linarith
  · rw [hFinrankEqMul]; linarith
end Arithmetic.F
end
end

section -- P.M08242
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
namespace LmulLintTheory
variable {F : Type} [Field F] [NumberField F]
/-- 化简后得到 Real.log |(n : ℝ)| ≤ intHt n。 -/ theorem logBound_61 (n : ℤ) : Real.log |(n : ℝ)| ≤ intHt n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [intHt]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)
/-- 改写后证明 intHt n = Real.log |(n : ℝ)|。 -/ theorem logEq_20 (n : ℤ) (h : n ≠ 0) : intHt n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold intHt; rw [max_eq_right h1]
/-- 改写后证明 intHt n ≤ B。 -/ theorem bBound_25 (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : intHt n ≤ B := by
  rw [logEq_20 n h]; exact hB
/-- 用归纳法证明 intHt (x ^ k) ≤ k * intHt x。 -/ theorem powLeMul_5 (x : ℤ) (k : ℕ) : intHt (x ^ k) ≤ k * intHt x := by
  induction k with
  | zero => simp [intHt]
  | succ k ih =>
    rw [pow_succ]
    have := arithmeticBound (x ^ k) x
    push_cast
    linarith
/-- 给出 intHt (a * b * c * e * f) 的上界。 -/ theorem mulLeAdd_51 (a b c e f : ℤ) : intHt (a * b * c * e * f) ≤ intHt a + intHt b + intHt c + intHt e + intHt f := by
  have := arithmeticBound (a * b * c * e) f
  have := arithmeticBound (a * b * c) e
  have := arithmeticBound (a * b) c
  have := arithmeticBound a b
  linarith
/-- 改写后证明 ∏ j, u j ^ (ex r j - 1) 非零。 -/ theorem prodNeZero_2 {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))
end LmulLintTheory
open LmulLintTheory in
/-- 清除分母后证明条件 FinrankCond_11。 -/ theorem lmulFinrank : FinrankCond_11 := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := fun x y => (hL F x y).1
  have hFinrankEq_68 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x := fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have hNormFinrankEq_4 : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y := fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have hL1Aux : (1 : ℝ) ≤ logDiscr F := oneBound_5 F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr2Aux : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hFinrankNeNe : (r : ℝ) ≠ 0 := by positivity
  have htrAux : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ hFinrankNeNe
  have ht0Aux : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have ht2Aux : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg ht0Aux (sub_nonneg.mpr hr2Aux)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have e6 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [arithmeticAbelianHeights_7]; push_cast; ring
  have hcF : (arithmeticAux_18 (finrank ℚ F) r : ℝ) = 100 * ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [arithmeticAux_18]; push_cast; ring
  have frameAux_9 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have hLogEqBy_72 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have hR0Aux : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have liminfAux : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F :=
    le_mul_of_one_le_right (by positivity) hL1Aux
  have hFinrankEq_32 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * logDiscr F) := by positivity
  have hPowEqLeMulOfOneLeRight_13 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * logDiscr F := le_mul_of_one_le_right hR0Aux hL1Aux
  have hRangeEq_4 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F := mul_le_mul_of_nonneg_right hr4 hD.le
  have hRkEqBy5 : (arithmeticAux_18 (finrank ℚ F) r : ℝ) ≤ (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
    exact le_mul_of_one_le_right (by positivity) hL1Aux
  have hAddNonneg_2 : (0 : ℝ) ≤ AbcStatement.ht X := le_trans (by positivity) hh
  have hDne : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have hL0Aux : (0 : ℝ) ≤ logDiscr F := by linarith
  have hE1 : (1 : ℝ) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, hsbAux, hM0Aux⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold NumFieldMvPolyRelInfinite.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ hsbAux))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero hM0Aux hM1
  have hPolyEqMinpoly : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have hCastNeZeroDistinct_10 : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : totalDegreeMul R LtA.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have idealEqTop : totalDegreeMul R LtA.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have hLmul_2 : totalDegreeMul R LtA.maxLeRange = R.φ := rfl
  have matrixAux_62 : totalDegreeMul R LtA.aevalEqCoeff = ((R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [NumFieldMvPolyRelInfinite.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable)) * singleIdentity
  have subringAux_19 : totalDegreeMul R LtA.b0A = ((R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [NumFieldMvPolyRelInfinite.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.mulBd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable)) * evalIdentity
  have hFinrankEq_61 : intHt R.M₀ ≤ ((finrank ℚ F : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F)) * logDiscr F :=
    bBound_25 _ hM0Aux (by have := hB.hLogBound_16; have := hB.gcd; linarith)
  have hFinrankEqBBound_4 : intHt R.mulBd ≤ finrank ℚ F * logDiscr F := bBound_25 _ hsa hB.mulBoundAux_39.1
  have lsb : intHt R.constantCoeffEqAdd ≤ finrank ℚ F * logDiscr F := bBound_25 _ hsbAux hB.finrankAux_3.1
  have hFinrankEqBBound_2 : intHt R.sumLeMul ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hna hB.mulBd.1
  have hFinrankEqBBound : intHt R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hnb hB.constantCoeffEqAdd.1
  have hFinrankEqBBound_3 : intHt R.notBallCountable ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hnc hB.sc.1
  have hMulBoundEq_17 : intHt R.M₁ ≤ intHt (R.mulBd ^ r) + intHt (R.constantCoeffEqAdd ^ r) + intHt R.sumLeMul + intHt R.nb + intHt R.notBallCountable :=
    mulLeAdd_51 _ _ _ _ _
  have hAddEqArithBound : intHt R.μ ≤ intHt R.M₀ + intHt R.M₁ := arithmeticBound _ _
  have hMulBoundEq_12 := powLeMul_5 R.mulBd r
  have hLmul := powLeMul_5 R.constantCoeffEqAdd r
  have submodEq_74 : (r : ℝ) * intHt R.mulBd ≤ r * (finrank ℚ F * logDiscr F) := mul_le_mul_of_nonneg_left hFinrankEqBBound_4 (by positivity)
  have hFinrankEqMulLeMulOfNonnegLeft_2 : (r : ℝ) * intHt R.constantCoeffEqAdd ≤ r * (finrank ℚ F * logDiscr F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : intHt (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤
      intHt R.μ + intHt (R.constantCoeffEqAdd ^ r) + intHt R.sumLeMul + intHt R.nb + intHt R.notBallCountable := mulLeAdd_51 _ _ _ _ _
  have lib : intHt (R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤
      intHt R.μ + intHt (R.mulBd ^ r) + intHt R.sumLeMul + intHt R.nb + intHt R.notBallCountable := mulLeAdd_51 _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F)) * logDiscr F +
      3 * r * finrank ℚ F * logDiscr F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := ⟨_, rfl⟩
  have hPowEq_613 : intHt (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤ K := by rw [hK]; linarith
  have hMulBoundEq_20 : intHt (R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤ K := by rw [hK]; linarith
  have ha0 : varLocalHeight (totalDegreeMul R LtA.aevalEqCoeff) ≤ intHt (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) + varLocalHeight (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [matrixAux_62]; exact this
  have hb0Aux : varLocalHeight (totalDegreeMul R LtA.b0A) ≤
      intHt (R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable) + varLocalHeight ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [subringAux_19]; exact this
  have hAuxBnd : (finrank ℚ F : ℝ) * varLocalHeight (R.a * R.ζ ^ r) ≤ logNorm R.a + finrank ℚ F * (r * logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.mulBoundAux_39.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm R.a / finrank ℚ F) = logNorm R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have powBoundAux_14 : (finrank ℚ F : ℝ) * varLocalHeight ((R.c - R.a) * R.ξ ^ r) ≤ logNorm (R.c - R.a) + finrank ℚ F * (r * logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.finrankAux_3.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm (R.c - R.a) / finrank ℚ F) = logNorm (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have hMulLeMulOfNonnegLeftEq_39 := mul_le_mul_of_nonneg_left ha0 hD.le
  have hMulLeMulOfNonnegLeftEq_45 := mul_le_mul_of_nonneg_left hb0Aux hD.le
  have hMulLeMulOfNonnegLeftEq_59 := mul_le_mul_of_nonneg_left hPowEq_613 hD.le
  have hMulLeMulOfNonnegLeftEq_38 := mul_le_mul_of_nonneg_left hMulBoundEq_20 hD.le
  have mulEq_60 := hFinrankEq_68 R.a hB.ha
  have mulEq := hFinrankEq_68 (R.c - R.a) hB.hb
  have SFIneq := hFinrankEq_68 R.c R.hc
  have arithmeticActionDistBound : logNorm R.a ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.boundedDegreePolynomial hD.le; linarith [mulEq_60.2]
  have ub : logNorm (R.c - R.a) ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.bbA hD.le; linarith [mulEq.2]
  have submodAux_54 : logNorm R.c ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.toAffPt hD.le; linarith [SFIneq.2]
  have ta := mul_le_mul_of_nonneg_left arithmeticActionDistBound ht0Aux
  have tb := mul_le_mul_of_nonneg_left ub ht0Aux
  have algMap3 := mul_le_mul_of_nonneg_left submodAux_54 ht0Aux
  have hU : (∏ j, R.arithmeticActionDistBound j ^ ex r j) ≠ 0 := by
    intro h0
    have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = (∏ j, R.arithmeticActionDistBound j ^ ex r j) * R.a₂ := R.singleIdentity
    rw [h0, zero_mul] at singleIdentity
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha singleIdentity
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.evalIdentity
    rw [h0, zero_mul] at evalIdentity
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb evalIdentity
  have hW : (∏ j, R.submodAux_54 j ^ ex r j) ≠ 0 := by
    intro h0
    have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = (∏ j, R.submodAux_54 j ^ ex r j) * R.c₂ := R.polynomialEqMvPolynomial
    rw [h0, zero_mul] at polynomialEqMvPolynomial
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc polynomialEqMvPolynomial
  have hga := prodNeZero_2 hU
  have hgb := prodNeZero_2 hV
  have hgcImpl := prodNeZero_2 hW
  have hNormFinrankEq_3 : logNorm R.φ = logNorm (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + logNorm (∏ j, R.ub j ^ (ex r j - 1)) +
      logNorm (∏ j, R.submodAux_54 j ^ (ex r j - 1)) := by
    show logNorm ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.submodAux_54 j ^ (ex r j - 1))) = _
    rw [hNormFinrankEq_4 _ _ (mul_ne_zero hga hgb) hgcImpl, hNormFinrankEq_4 _ _ hga hgb]
  have sAImpl := hB.mulBd.2.2
  have sBImpl := hB.constantCoeffEqAdd.2.2
  have intermediateFieldSubmatrix := hB.sc.2.2
  rw [e2] at sAImpl sBImpl intermediateFieldSubmatrix
  have idealMem := hB.idealMem
  have notBallCountable := hB.notBallCountable
  have hNormLeD := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨NormedFieldValMaxPadicAlgCl, realAux_64⟩ : ∃ NormedFieldValMaxPadicAlgCl : ℝ, NormedFieldValMaxPadicAlgCl = 2 * K + 2 * r * logDiscr F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * logDiscr F + 12 * finrank ℚ F + 6) + 3 * logDiscr F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (varLocalHeight (totalDegreeMul R LtA.aevalEqCoeff) + varLocalHeight (totalDegreeMul R LtA.b0A)) +
      finrank ℚ F * (δ * AbcStatement.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * AbcStatement.ht X) - finrank ℚ F * NormedFieldValMaxPadicAlgCl ≤ logNorm R.φ := by
    rw [realAux_64]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * logDiscr F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * logDiscr F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right ht2Aux (by positivity)
  have hFinrankEq_43 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * logDiscr F := le_mul_of_one_le_right (by positivity) hL1Aux
  have hFinrankEq_48 : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have addSubgroupLam : 2 * (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ arithmeticAux_18 (finrank ℚ F) r := by
    rw [hcF]; linarith
  have hMulLeMulOfNonnegRightEq_50 := mul_le_mul_of_nonneg_right addSubgroupLam hL0Aux
  have hFinrankEqBy_27 : NormedFieldValMaxPadicAlgCl ≤ (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
    rw [realAux_64, hK]; linarith
  have hMulLeMulOfNonnegLeftEq_58 := mul_le_mul_of_nonneg_left hFinrankEqBy_27 hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero hPolyEqMinpoly hCastNeZeroDistinct_10) R.hc
  · rw [idealEqTop]; exact pow_ne_zero _ hPolyEqMinpoly
  ·
    have h1 : logNorm (totalDegreeMul R LtA.c) ≤ intHt (Algebra.norm ℤ (totalDegreeMul R LtA.c)) := logBound_61 _
    rw [zc, hNormFinrankEq_4 _ _ (mul_ne_zero hPolyEqMinpoly hCastNeZeroDistinct_10) R.hc] at h1
    have h2 := (hFinrankEq_68 _ (mul_ne_zero hPolyEqMinpoly hCastNeZeroDistinct_10)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (arithmeticAux_18 (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : logNorm R.φ ≤ intHt (Algebra.norm ℤ (totalDegreeMul R LtA.maxLeRange)) := by rw [hLmul_2]; exact logBound_61 _
    rw [e6]; linarith
  ·
    have h1 : intHt (Algebra.norm ℤ (totalDegreeMul R LtA.maxLeRange)) ≤ finrank ℚ F * varLocalHeight R.φ := by
      rw [hLmul_2]; exact normLeFinrank _
    have h2 : varLocalHeight R.φ ≤ varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) +
        varLocalHeight (∏ j, R.submodAux_54 j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.submodAux_54 j ^ (ex r j - 1))
      have := Lmul (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show varLocalHeight ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.submodAux_54 j ^ (ex r j - 1))) ≤ _
      linarith
    have gAA : varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) ≤ varLocalHeight R.a + (r : ℝ) ^ 4 * logDiscr F :=
      hB.mulBd.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have gBA : varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) ≤ varLocalHeight (R.c - R.a) + (r : ℝ) ^ 4 * logDiscr F :=
      hB.constantCoeffEqAdd.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have maxAux_7 : varLocalHeight (∏ j, R.submodAux_54 j ^ (ex r j - 1)) ≤ varLocalHeight R.c + (r : ℝ) ^ 4 * logDiscr F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have hFinrankEq_69 : (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F =
        100 * ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * logDiscr F)) +
        100 * ((r : ℝ) ^ 4 * logDiscr F) := by rw [hcF]; ring
    have hLE : logDiscr F ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F := le_mul_of_one_le_left hL0Aux hE1
    have Q : varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) +
        varLocalHeight (∏ j, R.submodAux_54 j ^ (ex r j - 1)) ≤ 10 * AbcStatement.ht X := by
      have := hB.boundedDegreePolynomial; have := hB.bbA; have := hB.toAffPt
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith
end Arithmetic.F
end
end

section -- P.M79669
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
section DvdNotDvdNotUnit
variable {F : Type} [Field F] [NumberField F]
/-- 求出 logNorm x 的等价表达式。 -/ theorem normFinrankEqLog (x : 𝓞 F) : logNorm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold logNorm
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
/-- 改写后证明绝对范数的等式。 -/ theorem idealEq_60 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]
/-- 求出 logNorm (∏ j, u j ^ k j) 的等价表达式。 -/ theorem normFinrankEq {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [normFinrankEqLog, idealEq_60]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, normFinrankEqLog]
/-- 求出 (∑ i ∈ Finset.range n, (i + 1)) * 2 的等价表达式。 -/ theorem rangeEqAdd_9 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
/-- 用多项式估计证明 ∑ j, ex r j ≤ r ^ 4。 -/ theorem sumLePow_8 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := rangeEqAdd_9 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have h6Aux : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith
/-- 改写后证明 varLocalHeight (1 : 𝓞 F) ≤ 0。 -/ theorem valueNonpos_20 (hL : MaxDerivationCond) : varLocalHeight (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [intHt]
/-- 给出 varLocalHeight (x ^ k) 的上界。 -/ theorem powLeMul_21 (hL : MaxDerivationCond) (x : 𝓞 F) (k : ℕ) : varLocalHeight (x ^ k) ≤ k * varLocalHeight x := by
  induction k with
  | zero => simpa using valueNonpos_20 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]
/-- 给出 varLocalHeight (∏ j ∈ s, u j ^ k j) 的上界。 -/ theorem prodLeSum_4 (hL : MaxDerivationCond) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    varLocalHeight (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * varLocalHeight (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueNonpos_20 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, powLeMul_21 hL (u a) (k a)]
/-- 选取 u 使 u ≠ 0。 -/ theorem uNeIdeal_2 (hM : NumFieldIdealCond_8) (hL : MaxDerivationCond) (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧ varLocalHeight u ≤ logDiscr F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logDiscr F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hOneLeLogDiscr : 0 ≤ logDiscr F := by linarith [oneBound_5 F]
  have hNUImpl : 0 < Ideal.absNorm U := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm U := Nat.cast_pos.2 hNUImpl
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm U := Nat.one_le_cast.2 hNUImpl
  let t : ℝ := (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F)
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1Aux : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨u, hUBound_3, hu0, hw⟩ := hM F U hU (fun _ => t) (fun _ => ht) (by
    show (Ideal.absNorm U : ℝ) ≤ ∏ w : InfinitePlace F, t ^ w.mult
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hh : house (u : F) ≤ Real.exp (logDiscr F) * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hlh : varLocalHeight u ≤ logDiscr F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    unfold varLocalHeight
    calc Real.log (max 1 (house (u : F))) ≤ Real.log (Real.exp (logDiscr F) * t) := Real.log_le_log (by positivity)
            (max_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hOneLeLogDiscr) ht1Aux) hh)
      _ = logDiscr F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
          rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp, Real.log_rpow hN]
          ring
  have hspImpl : Ideal.span {u} ≤ U := (Ideal.span_singleton_le_iff_mem _).2 hUBound_3
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hspImpl
  have hubAux : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hubAux (by rw [hm, Ideal.mul_bot])
  have hMatrixBound_9 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hsplit : logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [normFinrankEqLog, hm, map_mul, Nat.cast_mul, Real.log_mul hN.ne' (Nat.cast_pos.2 hMatrixBound_9).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, hMatrixBound_9, ?_⟩
  have h1 := ((hL F u 0).2.2.2.2.2.1 hu0).2
  have h2 : (finrank ℚ F : ℝ) * varLocalHeight u ≤ finrank ℚ F * logDiscr F + Real.log (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * varLocalHeight u
        ≤ (finrank ℚ F : ℝ) * (logDiscr F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) := mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by field_simp
  linarith
end DvdNotDvdNotUnit
/-- 逐步推得条件 ArithCondCond_4。 -/ theorem splitAux : ArithCondCond_4 := by
  intro hS hM hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hOneLeLogDiscr : 0 ≤ logDiscr F := by linarith [oneBound_5 F]
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.mulMemBall (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} := (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have hInfinitePlaceEq_2 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  choose u m hu0 hum hlh hGLeLam hm0 hmdImpl using fun j => uNeIdeal_2 hM hL (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, ((Ideal.absNorm (m j) : ℕ) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have hspanA : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [hspanA, mul_comm]
    apply Ideal.mul_mem_mul
    · rw [hn]
      push_cast
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
    · exact (Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have hAy : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ logNorm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _
    rw [normFinrankEqLog]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  refine ⟨u, n, y₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have diffExp : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity), Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne'))]
      simp only [Real.log_pow]
    rw [diffExp]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * logDiscr F) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmdImpl j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * logDiscr F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * logDiscr F) := mul_le_mul_of_nonneg_right (by exact_mod_cast sumLePow_8 hr) (mul_nonneg hd.le hOneLeLogDiscr)
      _ = _ := by push_cast; ring
  · rw [← hy₂, mul_comm]
  · intro k hk
    have hyh : logNorm y ≤ finrank ℚ F * varLocalHeight y := ((hL F y 0).2.2.2.2.2.1 hy).2
    refine (prodLeSum_4 hL Finset.univ u k).trans ?_
    have hj : ∀ j, (k j : ℝ) * varLocalHeight (u j) ≤ (ex r j : ℝ) * (logDiscr F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := by
      intro j
      have hAlgNeZero : 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hInfinitePlaceEq_2 j))
      calc (k j : ℝ) * varLocalHeight (u j)
          ≤ k j * (logDiscr F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (add_nonneg hOneLeLogDiscr (div_nonneg hAlgNeZero hd.le))
    have hq : logNorm y / finrank ℚ F ≤ varLocalHeight y := by rw [div_le_iff₀ hd]; linarith
    calc ∑ j, (k j : ℝ) * varLocalHeight (u j)
        ≤ ∑ j, (ex r j : ℝ) * (logDiscr F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * logDiscr F + (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          push_cast
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * logDiscr F + logNorm y / finrank ℚ F := (add_le_add) (mul_le_mul_of_nonneg_right (by exact_mod_cast sumLePow_8 hr) hOneLeLogDiscr)
            (div_le_div_of_nonneg_right hAy hd.le)
      _ ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F := by push_cast; linarith
  · have hpr := normFinrankEq u (fun j => ex r j - 1) hu0
    rw [hpr]
    rw [normFinrankEqLog y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
    exact mul_le_mul_of_nonneg_left (by rw [hGLeLam j]; linarith) (by linarith)
end Arithmetic.F
end
end

section -- P.M01568
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
namespace NormEqProdEmbeddingsHxyTheory
variable {F : Type} [Field F] [NumberField F]
/-- 证明 ‖φ x‖ ≤ house x。 -/ theorem normLeHouse (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ
/-- 证明 house x ≤ B。 -/ theorem heightLeFinrank_4 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ
/-- 求出 Fintype.card (F →ₐ[ℚ] ℂ) 的等价表达式。 -/ theorem comapEqMul : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ
/-- 给出 (1 : ℝ) 的上界。 -/ theorem absNormBound (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h
/-- 求出 ₐ[ℚ] ℂ, ‖σ (x : F)‖ 的等价表达式。 -/ theorem prodEqNorm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]
/-- 给出 varLocalHeight (x * y) 的上界。 -/ theorem mulLeAdd_4 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine heightLeFinrank_4 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (normLeHouse _ φ) (normLeHouse _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
/-- 给出 varLocalHeight (x + y) 的上界。 -/ theorem addLeMax_9 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine heightLeFinrank_4 _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (normLeHouse _ φ) (normLeHouse _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤ max (varLocalHeight x) (varLocalHeight y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc varLocalHeight (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) := Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) := Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := by linarith
/-- 改写后证明 varLocalHeight (-x) = varLocalHeight x。 -/ theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold varLocalHeight
  rw [this]
/-- 给出 varLocalHeight x 的上界。 -/ theorem finrankBound_47 (x y : 𝓞 F) (hy : y ≠ 0) :
    varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y := by
  classical
  have hMaxEqLeMaxLeft_4 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := prodEqNorm y
  have hN1 := absNormBound y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have hrestA : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤ max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (normLeHouse (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ, comapEqMul]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (normLeHouse _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' hrestA (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hMaxEqLeMaxLeft_4)) (heightLeFinrank_4 _ hB key)
  have hd1Aux : 1 ≤ finrank ℚ F := Module.finrank_pos
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc varLocalHeight x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)) := Real.log_le_log (by positivity) hx
    _ = varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub hd1Aux, Nat.cast_one]
        rfl
/-- 证明 0 ≤ logNorm x 等条件。 -/ theorem finrankNonneg_2 (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x := by
  have h1 := absNormBound x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (normLeFinrank x)⟩
  unfold logNorm intHt
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)
/-- 改写后证明 logNorm (x * y) = logNorm x + logNorm y。 -/ theorem mulEqAdd_61 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : logNorm (x * y) = logNorm x + logNorm y := by
  have h1 := absNormBound x hx
  have h2 := absNormBound y hy
  unfold logNorm
  rw [map_mul, Int.cast_mul, abs_mul, Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]
/-- 由双向不等式得到 varLocalHeight (n : 𝓞 F) = intHt n。 -/ theorem arithmeticEqLog (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| := heightLeFinrank_4 _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have hNeA : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, comapEqMul]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := hNeA
  have hgeAux : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := normLeHouse (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold varLocalHeight intHt
  rw [le_antisymm hle' hgeAux]
/-- 求出 logNorm (n : 𝓞 F) 的等价表达式。 -/ theorem finrankEq_54 (n : ℤ) : logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold logNorm
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.cast_pow, abs_pow, Real.log_pow]
end NormEqProdEmbeddingsHxyTheory
/-- 由 F 推出 MaxDerivationCond。 -/ theorem finrankBoundFinrankNonneg : MaxDerivationCond := by
  intro F _ _ x y
  exact ⟨NormEqProdEmbeddingsHxyTheory.mulLeAdd_4 x y, NormEqProdEmbeddingsHxyTheory.addLeMax_9 x y, NormEqProdEmbeddingsHxyTheory.houseCanonicalEmbeddingEq x, valueNonneg_7 x,
    fun hy => NormEqProdEmbeddingsHxyTheory.finrankBound_47 x y hy, fun hx => NormEqProdEmbeddingsHxyTheory.finrankNonneg_2 x hx,
    fun hx hy => NormEqProdEmbeddingsHxyTheory.mulEqAdd_61 x y hx hy,
    fun n => ⟨NormEqProdEmbeddingsHxyTheory.arithmeticEqLog n, NormEqProdEmbeddingsHxyTheory.finrankEq_54 n⟩⟩
end Arithmetic.F
end
end

section -- P.M97386
noncomputable section
namespace Arithmetic.F
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory Module Arithmetic.modularCard
/-- 利用单调性证明条件 NumFieldIdealCond_8。 -/ theorem finrankFinrankPos_7 : NumFieldIdealCond_8 := by
  intro F _ _ I hI t ht hN
  have hd1Aux : 1 ≤ finrank ℚ F := Module.finrank_pos
  set D : ℝ := |((discr F : ℤ) : ℝ)| with den12
  have hD1 : 1 ≤ D := by
    have h0 : (discr F : ℤ) ≠ 0 := discr_ne_zero F
    rw [den12, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  have hc : Real.exp (logDiscr F) = Real.exp 1 * D := by
    unfold logDiscr; rw [Real.exp_add, Real.exp_log (by linarith)]
  have hc0 : 0 < Real.exp (logDiscr F) := Real.exp_pos _
  have hNpos : (0:ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.1 h))
  have hP0 : 0 ≤ ∏ w : InfinitePlace F, t w ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (ht w).le _
  have hprodA : ∏ w : InfinitePlace F, (Real.exp (logDiscr F) * t w) ^ w.mult = Real.exp (logDiscr F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult := by
    rw [Finset.prod_congr rfl (fun w _ => mul_pow (Real.exp (logDiscr F)) (t w) w.mult), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hkeyAux : (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F < ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) *
        ∏ w : InfinitePlace F, (Real.exp (logDiscr F) * t w) ^ w.mult := by
    have hDd : D ≤ D ^ finrank ℚ F := le_self_pow₀ hD1 (by omega)
    have hFinrankEqOneLePow : 1 ≤ D ^ finrank ℚ F := one_le_pow₀ hD1
    have hsq : Real.sqrt D ≤ D ^ finrank ℚ F := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h2Aux_5 : (2:ℝ) ^ finrank ℚ F < Real.exp 1 ^ finrank ℚ F := pow_lt_pow_left₀ (by have := Real.exp_one_gt_d9; linarith) (by norm_num) (by omega)
    have hcd : Real.sqrt D * 2 ^ finrank ℚ F < Real.exp (logDiscr F) ^ finrank ℚ F := by
      rw [hc, mul_pow]
      calc Real.sqrt D * 2 ^ finrank ℚ F ≤ D ^ finrank ℚ F * 2 ^ finrank ℚ F := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ < D ^ finrank ℚ F * Real.exp 1 ^ finrank ℚ F := mul_lt_mul_of_pos_left h2Aux_5 (by positivity)
        _ = Real.exp 1 ^ finrank ℚ F * D ^ finrank ℚ F := mul_comm _ _
    have hfac : 1 ≤ (2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    calc (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F
          = (Ideal.absNorm I : ℝ) * (Real.sqrt D * 2 ^ finrank ℚ F) := by ring
      _ < (Ideal.absNorm I : ℝ) * Real.exp (logDiscr F) ^ finrank ℚ F := mul_lt_mul_of_pos_left hcd hNpos
      _ ≤ Real.exp (logDiscr F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) * (Real.exp (logDiscr F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult) :=
            le_mul_of_one_le_left (mul_nonneg (by positivity) hP0) hfac
      _ = _ := by rw [hprodA]
  let f : InfinitePlace F → NNReal := fun w => ⟨Real.exp (logDiscr F) * t w, (mul_pos hc0 (ht w)).le⟩
  have hNN : ((Ideal.absNorm I : NNReal) * NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F) < convexBodyLTFactor F * ∏ w, f w ^ w.mult := by
    rw [← NNReal.coe_lt_coe]
    have e1 : (((Ideal.absNorm I : NNReal) * NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ℝ) = (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F := by
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs, NNReal.coe_ofNat, den12]
    have e2 : ((convexBodyLTFactor F * ∏ w, f w ^ w.mult : NNReal) : ℝ) = ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) *
          ∏ w : InfinitePlace F, (Real.exp (logDiscr F) * t w) ^ w.mult := by
      simp only [convexBodyLTFactor, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_real_pi, NNReal.coe_prod]
      congr 1
    rw [e1, e2]; exact hkeyAux
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero hI
  have hJcAux : ((FractionalIdeal.mk0 F ⟨I, hI'⟩ : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    simp
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt F (f := f) (FractionalIdeal.mk0 F ⟨I, hI'⟩) (by
    rw [convexBodyLT_volume, minkowskiBound.eq_1, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank, hJcAux, FractionalIdeal.coeIdeal_absNorm]
    simp only [Rat.cast_natCast, ENNReal.ofReal_natCast]
    calc (Ideal.absNorm I : ENNReal) * (2⁻¹ ^ nrComplexPlaces F * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal)) * 2 ^ finrank ℚ F
        ≤ (Ideal.absNorm I : ENNReal) * (1 * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal)) * 2 ^ finrank ℚ F := by
          gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 one_le_two)
      _ < _ := by rw [one_mul]; exact_mod_cast hNN)
  rw [hJcAux] at ha
  obtain ⟨u, hIntegerEq_2, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
  refine ⟨u, hIntegerEq_2, ?_, fun w => ?_⟩
  · rintro rfl; exact ha0 (by simp)
  · exact (hlt w).le
end Arithmetic.F
end
end

section -- P.M12375
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
/-- 用线性估计证明条件 ArithCondCond_31。 -/ theorem finrankRingOfIntegers : ArithCondCond_31 := by
  intro hunitAux_4 hunitAux_6 hRootAux_3 argumentAux_6 hDerivativeEq_7 F _ _ r hr X hClBallMem hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, toAffPt, boundedDegreePolynomial, bbA, hnc, hgcd⟩ := hunitAux_4 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero hClBallMem hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have hMulDivCancelRightEq : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have hradAux := hunitAux_6 F a c ha hc hb
  rw [hMulDivCancelRightEq] at hradAux
  obtain ⟨arithmeticActionDistBound, sumLeMul, a₂, hna, hSingleEq_21, singleIdentity, hSingleEq_24, hSingleEq_22⟩ := hRootAux_3 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, oneLeNorm, evalIdentity, hTuple, hHouse_14⟩ := hRootAux_3 F r hr (c - a) hb
  obtain ⟨submodAux_54, hSubmod_37, c₂, hAlgebraMapEq_26, semiconjByMatrix, polynomialEqMvPolynomial, subgroupSubmodSubgroup, hSubmod_17⟩ := hRootAux_3 F r hr c hc
  obtain ⟨ζ, α, mulBd, hsa, eα, na1, na2, hMulBound_73⟩ := argumentAux_6 F r (by omega) a ha
  obtain ⟨ξ, β, constantCoeffEqAdd, hsbAux, eβ, hMatEq_2, hRingOfIntegers_3, hPowBoundEq_7⟩ := argumentAux_6 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, mulBoundAux_3, hLogBound_16, hFinrankBound⟩ := hDerivativeEq_7 F a c hc
  refine ⟨⟨a, c, arithmeticActionDistBound, ub, submodAux_54, sumLeMul, nb, hSubmod_37, a₂, b₂, c₂, ζ, α, ξ, β, mulBd, constantCoeffEqAdd, s₀, t₀, M₀,
    singleIdentity, evalIdentity, polynomialEqMvPolynomial, eα, eβ, mulBoundAux_3, hc, ⟨hna, hnb, hAlgebraMapEq_26, hsa, hsbAux, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      toAffPt := toAffPt
      boundedDegreePolynomial := boundedDegreePolynomial
      bbA := bbA
      notBallCountable := hnc
      gcd := hgcd
      idealMem := by linarith
      mulBd := ⟨hSingleEq_21, hSingleEq_24, hSingleEq_22⟩
      constantCoeffEqAdd := ⟨oneLeNorm, hTuple, hHouse_14⟩
      sc := ⟨semiconjByMatrix, subgroupSubmodSubgroup, hSubmod_17⟩
      mulBoundAux_39 := ⟨na1, na2, hMulBound_73⟩
      finrankAux_3 := ⟨hMatEq_2, hRingOfIntegers_3, hPowBoundEq_7⟩
      hLogBound_16 := hLogBound_16
      hFinrankBound := hFinrankBound }
end Arithmetic.F
end
end

section -- P.M24503
namespace Arithmetic.F
open NumberField
/-- 给出 AbcStatement.ht (-(-(2 * (y + 1)⁻¹) + 1)) 的上界。 -/ theorem abcStatementBound_17 (hL : NumMap) (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ AbcStatement.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith
/-- 清除分母后证明条件 BddDegreeCond_14。 -/ theorem eqNegOfAddEqZeroLeftAddComm : BddDegreeCond_14 := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have hAddNeZero_5 : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, differentiableOnBall_3⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : AbcStatement.ht Y ≤ AbcStatement.ht X + 3 * Real.log 2 := differentiableOnBall_3 ▸ abcStatementBound_17 hL F X
  have hContinuousEqBy : maxLeRange X = -(Y ^ 2) + 1 := by
    rw [differentiableOnBall_3]; simp only [maxLeRange]; field_simp; ring
  have hOneEq_12 : Y ^ 2 = -(maxLeRange X) + 1 := by rw [hContinuousEqBy]; ring
  have hHahnSeriesEq : Y + 1 = 2 * (X + 1)⁻¹ := by rw [differentiableOnBall_3]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [hHahnSeriesEq]; field_simp; ring
  have hXLeMax : AbcStatement.ht X ≤ AbcStatement.ht Y + 3 * Real.log 2 := hXY ▸ abcStatementBound_17 hL F Y
  have S := (hL F Y).2.2.2.1
  have U1Impl := (hL F (-(Y ^ 2))).1
  have U2Impl := (hL F (Y ^ 2)).2.2.2.2
  have Vleft := (hL F (-(maxLeRange X))).1
  have Vright := (hL F (maxLeRange X)).2.2.2.2
  rw [← hContinuousEqBy] at U1Impl
  rw [← hOneEq_12] at Vleft
  constructor <;> linarith
end Arithmetic.F
end
