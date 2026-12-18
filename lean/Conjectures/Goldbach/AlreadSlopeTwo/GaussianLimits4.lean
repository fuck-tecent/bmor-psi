import Conjectures.Goldbach.AlreadSlopeTwo.UnipotentAverages2
import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits3
import Conjectures.Goldbach.AlreadSlopeTwo.LatticeRules
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds4
import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits3
import Conjectures.Goldbach.AlreadSlopeTwo.IdealNorms2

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

/-! 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 -/

section -- P.M74502
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA NatLtLtMul
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 给出 isHomogDvdCastRingHom 的逐点定义。 -/ def isHomogDvdCastRingHom (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
/-- 以 ζ E fun q => top n (![2, 1] q.1) q.2 定义此量。 -/
def valuationBound_7 (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2
omit [NeZero p] in
/-- 求出 isHomogDvdCastRingHom ζ E 的等价表达式。 -/ private theorem zetaEq_4 (E : Fin 2 → MSS → ZMod (p ^ n)) :
    isHomogDvdCastRingHom ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
/-- 求出 valuationBound_7 ζ E 的等价表达式。 -/
private theorem valuationBoundEqSzpiroCount (E : Fin 2 → MSS → ZMod (p ^ n)) : valuationBound_7 ζ E = ζ E (szpiroCount n ![2, 1]) := rfl
/-- 求出 RMA.radius (valuationBound_7 ζ E) ^ 2 的等价表达式。 -/
private theorem valuationBoundEqMul_3 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    RMA.radius (valuationBound_7 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← matEqPow, valuationBoundEqSzpiroCount, matrixEqSum_12 h hE]
  norm_num
/-- 逐点验证 let hP。 -/ theorem evalEqOnePoint_2 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    let hP := evalE7 p (onePt2 _) (isHomogDvdCastRingHom ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (valuationBound_7 ζ E) ^ 2 ≤ 5 * (n * κ) - RMA.radius hP ^ 2 := by
  intro hP
  have three := evalEqOnePoint W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : valuationBound_7 ζ E = (APF.RMA.box (zeta ζ (E 0)) (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1)))) := by
    rw [zetaEqSzpiroCount h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq, valuationBoundEqSzpiroCount]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zetaEq_2 h (coordGt2.1 hE), ← zetaEq_4] at three
  have hcoordEach := matBd hP (zeta ζ (E 0)) (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1)))
  rw [← split, matE hP (zeta ζ _), matE hP (APF.RMA.box _ _)] at hcoordEach
  rw [intIoi, valuationBoundEqMul_3 h hE]
  linarith
section zetaAux_14
variable (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
/-- 给出 submodAux_480 的逐点定义。 -/
private def submodAux_480 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω, sigmaAux q l₂]
/-- 化简后得到关于ResGeo.DetBy的断言。 -/
private theorem submodSigma (v : Fin 3) : ResGeo.DetBy (submodAux_480 q l₁ l₂ v) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [submodAux_480, e₁, e₂]
/-- 用模整数环定义 shift。 -/ private def shift (E : Fin 2 → MSS → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : MSS) : ZMod (p ^ n) :=
  E α ω + ![(sigmaAux q l₁ ω : ZMod (p ^ n)), sigmaAux q l₂ ω] α
omit [NeZero p] in
include hq hi in
/-- 以 l * √(Real.log 2) 为上界。 -/ private theorem distLeLog_16 (z : Fin 3 → W.M.F) :
    ∑ v, dist (APF.RMA.box (z v) (lab W l (submodAux_480 q l₁ l₂ v))) (APF.RMA.box (z v) (filterAux_4 W l q l₁ l₂ v)) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω := hi.2.1.rootConjecture (submodSigma 1)
  have carry : dist (ResGeo.entF W fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω) (ResGeo.entF W fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((ResGeo.distEqSub_2 loc fun _ _ e => congrArg (· % q) e).trans_le (subLeLog_3 loc ?_))
    intro ω
    linarith [sigmaLtQ hq l₁ ω, sigmaLtQ hq l₂ ω]
  have one := distBd (z 1) (lab W l (submodAux_480 q l₁ l₂ 1)) (z 1) (filterAux_4 W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show filterAux_4 W l q l₁ l₂ 0 = lab W l (submodAux_480 q l₁ l₂ 0) from rfl,
    show filterAux_4 W l q l₁ l₂ 2 = lab W l (submodAux_480 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))
include h hE hi in
/-- 逐点验证g的等式。 -/ private theorem labEq_21 {g : sgEquiv} (hg : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α)
    (hW : moveVar g (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) = ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (v : Fin 3) :
    g • (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v))) = (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v))) := by
  obtain ⟨u₀, u₁, -⟩ := ResGeo.indepIff.1 (coordGt2.1 hE)
  have u : ∀ v, LocU (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (ResGeo.indepIff.1 (addGt2 (coordGt2.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (submodAux_480 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (submodSigma v)
  have move : moveVar g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + submodAux_480 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [submodAux_480, h₀, h₁, add_add_add_comm]
  rw [ResGeo.isoWithEq, (lab_7 l ind.2.1).2.mono (submodSigma v) g hW]
  exact (congrArg (APF.RMA.box · _) ((zetaEq h (u v) g).trans (congrArg _ move))).trans (zetaEq_3 h (u v) ind Nat.cast)
omit [Fact p.Prime] in
include hE hi in
/-- 证明LocU的等式。 -/ private theorem shiftGt : (LocU fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) := hi.mvPDvdEval hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
include h hE hq hi in
/-- 以 2 * δ + 2 * l * √(Real.log 2) 为上界。 -/ private theorem distLeLog_9 {δ : ℝ}
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ δ) :
    dist (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := ResGeo.locE5 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v)))) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, evalEqEq_7 p W g injectiveOnePoint]
    simp only [labEq_21 h hE hi hg' hW]
  have move : g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) = (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)) := by
    rw [ResGeo.isoWithEq, labSigma, (lab_7 _ hi.2.1).2 g hW, valuationBoundEqSzpiroCount, h.zMod_5 E _ g hE, funext hg', valuationBoundEqSzpiroCount]
  have opTgt : dist h₀ (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((distBd22 p injectiveOnePoint _ _ _).1.trans (distLeLog_16 hq hi _)) hδ)
  have valuationIff_2 : dist h₀ (g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) = dist h₀ (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) := by
    rw [← dist_smul g h₀ (APF.RMA.box _ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) h₀]
include h hE hi in
/-- 改写后证明左端表达式等于 2 * (n * κ)。 -/
private theorem matrixEqMul_44 : RMA.cPair (zeta ζ (E 0)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) = 2 * (n * κ) := by
  have := matrixEq_287 h hE hi (topBot_9 _) (lab_7 (3 / 2 * l) hi.2.1) (szpiroCount n (Pi.single 0 1)) (szpiroCount n ![2, 1])
  rw [boxEqTop, matrixEqSum_12 h hE, szpiroCountEqZeta h hE] at this
  simpa using! this
include h hE in
/-- 以 c * (n * κ₁) 为上界。 -/ private theorem matrixLeMul_8 {Δ : Type} {A : MSS → ZMod (p ^ n)} {Z : MSS → Δ} (hA : LocU A) (hAZ : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (ResGeo.pairV A Z)) (c : ℝ≥0) :
    RMA.cPair (zeta ζ fun ω => A ω + E 0 ω) (APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z))) ≤ c * (n * κ₁) := by
  have u₀ : LocU (E 0) := (ResGeo.indepIff.1 (coordGt2.1 hE)).1
  have u : LocU (ResGeo.pairV A (E 0)) := ResGeo.indepIff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have specA : ResGeo.SmComb W (ResGeo.pairV A Z) (zeta ζ A) := zetaAux_3 h hA fun _ _ e => congrArg Prod.fst e
  have fL : ResGeo.SmComb W (ResGeo.pairV A Z) (lab W c (ResGeo.pairV A Z)) := lab_7 c hi.2.1
  have evalBd := distBd (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z))) (zeta ζ (E 0))
  rw [dist_self, add_zero, zetaEq_2 h u, boxMidEqL (zeta ζ A), ← szpiroCountEqZeta h hE, valuationBoundEqSzpiroCount, addEq_278 h hE hi fL] at evalBd
  have sq := pow_le_pow_left₀ dist_nonneg evalBd 2
  rw [h.prod E _ _ _ _ _ hE hi specA fL, h.add E _ _ hE, boxMidEqL (ζ E _), dist4, intIoi, intIoi,
    matrixEqMul_31 h hA hAZ, zetaEqMul h hA, zetaEqMul h (ResGeo.indepIff.1 (addGt2 u)).1,
    ← matEqPow (APF.RMA.box _ _), matrixEq_287 h hE hi fL fL, matEqPow, matEqPow] at sq
  rw [valuationBoundEqSzpiroCount]
  linarith
include h hE hq hi in
/-- 利用外延性证明赋值的比较关系。 -/ private theorem matrixLeBinEntropy (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    RMA.cPair (zeta ζ (shift E q l₁ l₂ 0)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have padicNormPLtOne : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, hYDvdQ, hA, hAZ, hY, opTgt⟩ := flatLeCard (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace opTgt := opTgt.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have binBd : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q → √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((powLeBinEntropy h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : ResGeo.DetBy (ResGeo.pairV Y (sigmaAux q l₂))
      (ResGeo.pairV (fun ω => (Y ω : ZMod (p ^ n))) (ResGeo.pairV (fun ω => Y ω / p ^ n) (sigmaAux q l₂))) := fun ω ω' e => by
    simp only [ResGeo.pairV, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have univ6 : ResGeo.DetBy (ResGeo.pairV (fun ω => (Y ω : ZMod (p ^ n))) (ResGeo.pairV (fun ω => Y ω / p ^ n) (sigmaAux q l₂)))
      (ResGeo.pairV Y (sigmaAux q l₂)) := fun ω ω' e => by
    simp only [ResGeo.pairV, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := matrixLeMul_8 h hE hA hAZ (hY.mono (fun _ _ e => e) univ6) (3 / 2 * l)
  rw [show lab W _ _ = lab W _ (ResGeo.pairV Y (sigmaAux q l₂)) from congrArg (_ • ·) (ResGeo.leBdEq univ6 back)] at exact
  have impMulDivCan : LocU (shift E q l₁ l₂ 0) := (ResGeo.indepIff.1 (coordGt2.1 (shiftGt hE hi).1)).1
  have hZModEqIndepIff : LocU fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (ResGeo.indepIff.1 (addGt2 (ResGeo.indepIff.2
    ⟨hA, (ResGeo.indepIff.1 (coordGt2.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (univ6 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have derivationRatFunc_2 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (distLeMul_36 h impMulDivCan hZModEqIndepIff).trans (mul_le_mul_of_nonneg_left (binBd
      (ResGeo.binBd2 ((impMulDivCan.1.evalEqZero hZModEqIndepIff.1).comp fun x => x.1 - x.2) 0) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω ?_).trans opTgt) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have mvPLeRk : ∀ {Z : MSS → ℕ}, (∀ ω, Z ω < q) → (Set.range (ResGeo.pairV Z (sigmaAux q l₂))).ncard ≤ q ^ 2 := fun hZImpl => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [hZImpl ω, sigmaLtQ hq]
  have logLePow_31 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have differentiableOnGtEval : dist (labSigma W l q l₁ l₂) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂))) ≤ 3 * l * η := by
    have h₁ := binBd (ResGeo.subLeBinEntropy hi.2.1 hY.2.1 (mvPLeRk (sigmaLtQ hq l₁))) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω (Prod.ext e rfl)).trans opTgt) (Real.log_natCast_nonneg _) logLePow_31
    have h₂ := binBd (ResGeo.subLeBinEntropy hY.2.1 hi.2.1 (mvPLeRk hYDvdQ)) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω (Prod.ext e.symm rfl)).trans opTgt) (Real.log_natCast_nonneg _) logLePow_31
    have swap := ResGeo.logBdLe (hY.2.1.evalEqZero hi.2.1) (Z' := ResGeo.pairV (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (ResGeo.pairV Y (sigmaAux q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (distBd73 W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have val7 : RMA.radius (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have hOnePointDistinct_2 : 0 ≤ n * κ := zetaEqMul h impMulDivCan ▸ sq_nonneg _
    have h₁ : RMA.radius (valuationBound_7 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [valuationBoundEqMul_3 h hE, mul_pow, Real.sq_sqrt hOnePointDistinct_2]; linarith) (by positivity) |>.2
    have h₂ : RMA.radius (labSigma W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(labSigmaEqLog W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt padicNormPLtOne]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) padicNormPLtOne]) (by positivity) |>.2
    have h₃ := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) 0 0
    rw [boxEqTop] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := matLeDist (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := matLeDist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))
    (APF.RMA.box (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂))))
  have dp := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂)))
  rw [dist_self, zero_add] at dp
  rw [matE (APF.RMA.box _ _), matE (APF.RMA.box _ _)] at c₁
  rw [zetaEqMul_2 h hZModEqIndepIff] at c₂
  replace c₁ := c₁.trans (mul_le_mul val7 derivationRatFunc_2 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans differentiableOnGtEval) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith
end zetaAux_14
/-- 给出 2 * (n * κ) - 3 / 2 * l * (n * κ₁) 的上界。 -/ theorem mulLeLog_6 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ δ) : 2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hEImpl, hi'⟩ := shiftGt hE hi
  have evalBd := matLeDist (zeta ζ (shift E q l₁ l₂ 0)) (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂))
    (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))
  rw [matrixEqMul_44 h hEImpl hi', zetaEqMul_2 h (ResGeo.indepIff.1 (coordGt2.1 hEImpl)).1] at evalBd
  linarith [matrixLeBinEntropy h hE hq hi hl hε hε', mul_le_mul_of_nonneg_left (distLeLog_9 h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]
end APF.Ultralimits
end
end

section -- P.M46114
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 选取 q 使 Odd q。 -/ theorem addBound_174 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith
/-- 选取 l₁、l₂ 使 l₁ ≠ l₂。 -/ theorem pairwiseGtDisjoint (q : ℕ) (I : Finset MAI) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (filterLab q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega
namespace UFTopUnif
variable {R : UFTopUnif}
/-- 给出 Real.log (q i) 的上界。 -/ theorem logBound_14 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendstoFilter.eventually_ge_atTop 4] with i h SubmodIdealCondCond
  have LamAlgebraicNumbersCondition : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [powBoundAux_25 SubmodIdealCondCond LamAlgebraicNumbersCondition (by norm_num : 10 < 11), one_le_pow₀ (n := 10) LamAlgebraicNumbersCondition]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [powBoundAux_25 SubmodIdealCondCond LamAlgebraicNumbersCondition (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) LamAlgebraicNumbersCondition]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg LamAlgebraicNumbersCondition)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le
/-- 证明与I有关的存在性结论。 -/
theorem FilterPrimesPrimes.pairwiseGtDisjoint {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) :
    ∃ I : ℕ → Finset MAI, ∀ᶠ p in R.filterPrimes, DependsOn (fun ω α => E p α ω) (I p.1 : Set MAI) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.subA i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.aMembershipEventuallyMem] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)
variable {Z : Fin 2 → smVarieties} {z : Fin 2 → ℕ → ℝ}
/-- 逐步推得 R.MesUnif (Z 0 + Z 1) (z 0)。 -/ theorem LocMeasureCond_2.sizeLeMax (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.MesUnif (Z 0 + Z 1) (z 0) := by
  have below : R.BelowA (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hZImpl.addGtLog 1).finEqRk
    filter_upwards [hz, tendstoFilter.eventually_ge_atTop 1] with i hz LamAlgebraicNumbersCondition
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg LamAlgebraicNumbersCondition])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (prodMes.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top prodMes _)
  exact (updateGt_3 hZImpl 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.addGtLog 0
/-- 以 ![Z 0, Z 0 + Z 1, Z 1] 定义此量。 -/ def fmA (Z : Fin 2 → smVarieties) : Fin 3 → smVarieties := ![Z 0, Z 0 + Z 1, Z 1]
/-- 选取 y 使 R.MesUnif (fmA Z v) y。 -/ theorem LocMeasureCond_2.existsForms (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) : ∃ y, R.MesUnif (fmA Z v) y := by
  fin_cases v
  exacts [⟨_, hZImpl.addGtLog 0⟩, ⟨_, hZImpl.sizeLeMax hz⟩, ⟨_, hZImpl.addGtLog 1⟩]
/-- 利用外延性证明和的等式。 -/ theorem FilterPrimesPrimes.fmA {E} (h : R.FilterPrimesPrimes Z E) (v : Fin 3) :
    R.FilterPrimesPrimes (fun _ : Unit => fmA Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.mvPDvdEval (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (cGt 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, UFTopUnif.fmA]
  · exact h.comp (e 1)
end UFTopUnif
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) {Z : Fin 2 → smVarieties} {z : Fin 2 → ℕ → ℝ}
/-- 给出 adjoinEqA 的逐点定义。 -/ def adjoinEqA (Z : Fin 2 → smVarieties) (v : Fin 3) : S.X := S.K (fun _ : Unit => UFTopUnif.fmA Z v) fun p => top R.n 1 p.2
/-- 证明S.SuccH的等式。 -/ theorem resGt_2 (hZImpl : R.LocMeasureCond_2 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.FilterPrimesPrimes Z E) (v : Fin 3) :
    S.SuccH (fun p => S.A.reduceFil p.2 (S.rep (S.adjoinEqA Z v) p.1)) fun p => isHomogDvdCastRingHom (S.ζ p) (E p) v :=
  (resGt (S.inlCondRep _)).opTgt (S.overEqUnfoldGt (fun _ => hZImpl.existsForms hz v) (hE.fmA v) _)
end IndepH
end APF.Ultralimits
end
end

section -- P.M84940
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 清除分母后证明平方根的比较关系。 -/ theorem dLePow_4 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) : D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) (q l₁ l₂ : ℕ → ℕ)
/-- 要求 0 ≤ c 等条件。 -/ def distLeAdd (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
/-- 用finiteTypeEqSpec定义 lamMatrixZMod。 -/ abbrev lamMatrixZMod (v : Fin 3) (i : ℕ) : S.A.M.F := finiteTypeEqSpec S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.matZMod i) v
variable {S q l₁ l₂} {c : ℝ}
/-- 以 c * R.sumEv i ^ 3 为上界。 -/ theorem distLeAdd.expE (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.sumEv i ^ 3 := by
  filter_upwards [h.2, S.logLeLam_2] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr
/-- 用线性估计证明 0 < R.matZMod i 等条件。 -/ theorem distLeAdd.delta (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.matZMod i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.matZMod i ≤ 2 + 2 * c := by
  filter_upwards [h.expE, R.oneLeMatrixZMod] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith
/-- 利用单调性证明关于矩阵的断言。 -/
theorem distLeAdd.submodCondFilter (h : S.distLeAdd q l₁ l₂ c) (v : Fin 3) : S.SubmodCond_8 1 (S.lamMatrixZMod q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF S.A.F (filterLab (q i) (l₁ i) (l₂ i))) Unit ((S.lamMatrixZMod q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.expE, S.tendstoGtLam_11.eventually_gt_atTop 0, R.cBound_7 c, R.cBound_7 (2 * S.c₀), R.cBound_7 1] with
    i ⟨q3A, _, hl, _⟩ hc analyticAtA algMap3 hcAux_4 t1
  obtain ⟨f, hD, w⟩ := labBound (ρ := R.matZMod i) (l := S.lam i) S.hA (by exact_mod_cast analyticAtA.ne')
    (dependsOnSubmod_3 (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← filterEqLab] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact supportMonomMatrix _ _, hD.trans ?_⟩, w⟩
  have finrankEqProd : RMA.radius (filterAux_4 S.A.toGsGeo (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.sumEv i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (valNN _) (by positivity) two_ne_zero).1 ?_
    rw [((labSigmaEqLog _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (powBoundAux_25 algMap3 t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.sumEv i ^ 2 + R.sumEv i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.sumEv i ^ 2 := by ring
    _ ≤ _ := powBoundAux_25 hcAux_4 t1 (by norm_num)
/-- 逐步推得矩阵的等式。 -/ theorem distLeAdd.distEqFilter (h : S.distLeAdd q l₁ l₂ c) : (fun i => dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))
    (labSigma S.A.toGsGeo (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendstoGtLam_11.const_div_atTop c
    have h₂ := S.tendstoGtLam_11.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendstoGtLam_11.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨q3A, odd, hl, hq⟩ ⟨r, hδ⟩ analyticAtA small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  have bound := distLeLog_5 S.hA q3A odd hl r hδ
  rw [NNReal.coe_natCast] at bound
  have δpos : 0 ≤ 2 + 2 * c := by linarith only [h.1]
  have key := dLePow_4 analyticAtA δpos hq bound
  exact key.trans (mul_le_mul_of_nonneg_right small analyticAtA.le)
/-- 逐步推得S.SuccH的等式。 -/ theorem distLeAdd.eval8 (h : S.distLeAdd q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.IntLog (y v)) {I : ℕ → Finset MAI}
    (hI : ∀ i, Disjoint (I i) (filterLab (q i) (l₁ i) (l₂ i)))
    (wyA : ∀ i v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.TorH}
    (hw : ∀ v, S.SuccH (fun p => S.A.reduceFil p.2 (y v p.1)) (w v)) :
    S.SuccH (fun p => resAux_9 S.A p.2 fun v => (APF.RMA.box (w v p) (filterAux_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)))
      fun p => (APF.RMA.box (resAux_9 S.A p.2 (w · p)) (labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))) := by
  have my := fun v => submodCond_7 (hy v)
  have memSupportIffCoeffSum := fun v => (h.submodCondFilter v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), massOnePoint S.A (fun v => (APF.RMA.box (y v i) (S.lamMatrixZMod q l₁ l₂ v i))) =
      (APF.RMA.box (massOnePoint S.A (y · i)) (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 memSupportIffCoeffSum, eventually_all.2 fun v => (h.submodCondFilter v).2] with i my memSupportIffCoeffSum wf
    exact dBoxGt (fun v => (my v).2.1) (fun v => (memSupportIffCoeffSum v).2.1) (hI i) (wyA i) wf
  have h₁ := eventually_all.2 fun v => distLeOne_3 (my v).tendstoGtCompletion_2 (memSupportIffCoeffSum v).tendstoGtCompletion_2
  have h₂ := (filterLeOne le_rfl fun v => (my v).box (memSupportIffCoeffSum v)).2
  obtain ⟨ty, h₄⟩ := filterLeOne one_le_two my
  have aevalMemSubmod_2 := (filterLeOne one_le_two memSupportIffCoeffSum).1
  simp only [one_mul] at ty aevalMemSubmod_2
  have h₃ := distLeOne_3 ty aevalMemSubmod_2
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.reduceFil p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · p.1)) (labSigma S.A.toGsGeo (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) := ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.filterPrimesEq _).add (h.distEqFilter.comp_tendsto R.tendstoFilterPrimes))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendstoFilterPrimes.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨q3A, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← resEqLabSigma]
  simp only [← resEqFilter]
  exact (distBound_139 p.2 add (fun v => (distLeLog_4 (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end IndepH
end APF.Ultralimits
end
end

section -- P.M32500
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 给出 Real.binEntropy (1 / J) 的上界。 -/ theorem binEntropyLeLog {J : ℝ} (hJA : 1 < J) : Real.binEntropy (1 / J) ≤ (Real.log J + 1) / J := by
  have h₀ : 0 < 1 - 1 / J := by rw [sub_pos, div_lt_one (by linarith)]; exact hJA
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h₀)) h₀.le
  rw [mul_sub, mul_inv_cancel₀ h₀.ne', Real.log_inv] at h₁
  have h₂ : Real.log (1 / J) = -Real.log J := by rw [one_div, Real.log_inv]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h₂, add_div]
  linarith [show Real.log J / J = 1 / J * Real.log J by ring]
/-- 给出 (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n 的上界。 -/ theorem powLeLog_7 {n k k₁ l e N u L g : ℝ} (hl : 0 < l) (hu : √u ≤ g) (hL : √u * √L ≤ g)
    (h : 2 * (n * k) - 3 / 2 * l * (n * k₁) ≤ √(n * k) * (2 * (e + √(5 * (n * k) - N ^ 2)) + 2 * l * √(Real.log 2)) + 30 * l * √u * (√(n * k) + l * √L)) :
    (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n ≤ √(n * (k / l ^ 2)) * (2 * √(Real.log 2) + 2 * (e / l + √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2))) +
      30 * (g * √(n * (k / l ^ 2)) + g) := by
  have root : ∀ x, √x = √(x / l ^ 2) * l := fun x => by
    rw [Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le, div_mul_cancel₀ _ hl.ne']
  rw [root (n * k), root (5 * (n * k) - N ^ 2), mul_div_assoc n, show (5 * (n * k) - N ^ 2) / l ^ 2 = 5 * (n * (k / l ^ 2)) - (N / l) ^ 2 by ring] at h
  set a := √(n * (k / l ^ 2))
  set b := √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2)
  have err : √u * a + √u * √L ≤ g * a + g := add_le_add (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)) hL
  refine le_of_mul_le_mul_right ?_ (pow_pos hl 2)
  calc (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n * l ^ 2 = 2 * (n * k) - 3 / 2 * l * (n * k₁) := by field_simp
    _ ≤ _ := h
    _ = (a * (2 * √(Real.log 2) + 2 * (e / l + b)) + 30 * (√u * a + √u * √L)) * l ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr
/-- 化简后得到极限的等式。 -/ theorem UFTopUnif.tendstoGtFilter_3 (R : UFTopUnif) :
    Tendsto (fun i => √(1 / R.sumEv i)) (R.U : Filter ℕ) (𝓝 0) := by
  simpa using ((tendsto_atTop.2 R.cBound_7).const_div_atTop 1).sqrt
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
include S in
/-- 利用单调性证明对数的比较关系。 -/ theorem binEntropyBound_3 {q : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ c * Real.log (R.J i)) : ∀ᶠ i in (R.U : Filter ℕ),
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) ≤ √(1 / R.sumEv i) ∧
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) * √(Real.log (q i)) ≤ √(1 / R.sumEv i) := by
  filter_upwards [hq, S.logLeLam_2, R.cBound_7 (2 + 3 * c), R.powEq_142, UFTopUnif.tendstoFilter.eventually_gt_atTop 1] with
    i hq ⟨l₁, l₂⟩ algMap3 ⟨e, _⟩ LamAlgebraicNumbersCondition
  set t := R.sumEv i
  have t1 : 1 ≤ t := by linarith
  have comapSubtype : Real.log (R.J i) ≤ t := l₁.trans l₂
  have lq : Real.log (q i) ≤ c * t := hq.trans (by gcongr)
  have u : Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i) ≤ t ^ 2 / t ^ 20 :=
    calc _ ≤ (Real.log (R.J i) + 1) / R.J i + 3 * (1 / R.J i) * Real.log (q i) := by
          gcongr; exact binEntropyLeLog LamAlgebraicNumbersCondition
      _ = (Real.log (R.J i) + 1 + 3 * Real.log (q i)) / t ^ 20 := by rw [← e]; ring
      _ ≤ _ := by gcongr; nlinarith
  have rkEqSm : ∀ a < 20, t ^ a / t ^ 20 ≤ 1 / t := fun a ha => by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
    exact pow_le_pow_right₀ t1 ha
  refine ⟨Real.sqrt_le_sqrt (u.trans (rkEqSm 2 (by norm_num))), ?_⟩
  rw [← Real.sqrt_mul' _ (Real.log_natCast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ t ^ 2 / t ^ 20 * t ^ 2 := mul_le_mul u (lq.trans (by nlinarith)) (Real.log_natCast_nonneg _) (by positivity)
    _ = t ^ 4 / t ^ 20 := by ring
    _ ≤ _ := rkEqSm 4 (by norm_num)
/-- 化简后得到极限的等式。 -/ theorem SuccH.tendstoGtLam {S : IndepH R} {w w' : S.TorH} (h : S.SuccH w w') {s : ℝ}
    (hs : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 s)) : Tendsto (fun p => RMA.radius (w' p) / S.lam p.1) R.filterPrimes (𝓝 s) := by
  have sub : (fun p => RMA.radius (w' p) - RMA.radius (w p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      simpa [RMA.radius, dist_comm (w p)] using abs_dist_sub_le (w' p) (w p) 0)) h
  simpa [sub_div] using sub.tendsto_div_nhds_zero.add hs
end IndepH
end APF.Ultralimits
end
end

section -- P.M68131
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 改写后证明模整数环的等式。 -/ theorem resGtEvalEq {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.IntLog (y v)) :
    S.SuccH (fun p => S.A.reduceFil p.2 (S.triA (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _) (fun v => S.A.reduceFil p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine isBigOOfBound ((filterLeOne one_le_two fun v => submodCond_7 (h v)).2.mono fun p hp => ?_)
  rwa [← triE] at hp
/-- 利用单调性证明与模整数环有关的存在性结论。 -/ theorem filterNeFilterPrimes {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.FilterPrimesPrimes Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧ (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.filterPrimes, Indep (fun ω α => E p α ω) (ResGeo.pairV (sigmaAux (q p.1) (l₁ p.1)) (sigmaAux (q p.1) (l₂ p.1)))) ∧
      S.SuccH (fun p => evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _)
          (fun v => (APF.RMA.box (isHomogDvdCastRingHom (S.ζ p) (E p) v) (filterAux_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)))
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => (APF.RMA.box (evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _) (isHomogDvdCastRingHom (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2))) (labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)))) := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  obtain ⟨I, hI⟩ := hE.pairwiseGtDisjoint
  have adm : ∀ v, S.IntLog (S.rep (S.adjoinEqA Z v)) := fun v => (S.inlCondRep _).1
  choose I' hI' using fun v i => ((adm v).fin i).exElimInrSr
  choose q odd hq using fun i => addBound_174 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => pairwiseGtDisjoint (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧ (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have minpolyIdentity : S.distLeAdd q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, UFTopUnif.logBound_14 (hq.mono fun i h => h.2.2), S.logLeLam_2] with i h lq ⟨hJA, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    minpolyIdentity.eval8 adm hd (fun i v => hI' v i _ ?_) (S.resGt_2 hZImpl hz hE)⟩
  · exact ResGeo.indepA hp dependsOnA ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right
/-- 逐步推得极限的等式。 -/ theorem tendstoGtEvalEq {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.FilterPrimesPrimes Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => RMA.radius (evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _)
        (isHomogDvdCastRingHom (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.filterPrimes
      (𝓝 (S.SSImpl (S.valLePow3.ζ 1 (Z 0)) (S.valLePow3.ζ 1 (Z 0 + Z 1)) (S.valLePow3.ζ 1 (Z 1)))) := by
  have rep := fun v => S.inlCondRep (S.adjoinEqA Z v)
  have lim := (S.tendstoGtTri (rep 0) (rep 1) (rep 2)).comp R.tendstoFilterPrimes
  have evalBd : S.SuccH (fun p => resAux_9 S.A p.2 fun v => S.A.reduceFil p.2 (S.rep (S.adjoinEqA Z v) p.1))
      fun p => resAux_9 S.A p.2 (isHomogDvdCastRingHom (S.ζ p) (E p)) := IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (distBd22 p.2 injectiveOnePoint _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.resGt_2 hZImpl hz hE v)
  refine ((S.resGtEvalEq fun v => (rep v).1).trans evalBd).tendstoGtLam ?_
  simp only [AGG.res3]
  exact lim
/-- 给出 (2 * S.κ - 3 / 2 * S.κ₁) * R.n 的上界。 -/
theorem filterLeLog (hn : 0 < R.n) : ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, 0 < R.logLeRk2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.SSImpl (S.valLePow3.ζ 1 (Z 0)) (S.valLePow3.ζ 1 (Z 0 + Z 1)) (S.valLePow3.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hZImpl _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, opTgt⟩ := S.filterNeFilterPrimes hZImpl hz
  have e := IsLittleO.tendsto_div_nhds_zero opTgt
  have N := S.tendstoGtEvalEq hZImpl hz hE
  have k := S.hTendstoGtLam.comp R.tendstoFilterPrimes
  have k₁ := S.hTendstoGtLam_2.comp R.tendstoFilterPrimes
  have g := R.tendstoGtFilter_3.comp R.tendstoFilterPrimes
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have binBd := S.binEntropyBound_3 (by positivity) (UFTopUnif.logBound_14 (hq.mono fun i h => h.2.2))
  filter_upwards [S.lam3, hE.1, hi, tendsto_comap.eventually R.aMembershipEventuallyMem, R.tendstoFilterPrimes.eventually
    (hq.and (binBd.and ((UFTopUnif.tendstoFilter.eventually_ge_atTop 2).and (S.tendstoGtLam_11.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, NumFieldIsCMCond, analyticAtA⟩
  have J0A : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.prLePow hw (by linarith)).2.2.2
  have colEqMemValSubring : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have q2A : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' J0A]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (evalEqOnePoint_2 hζ hu)
  refine powLeLog_7 analyticAtA f₁ f₂ (mulLeLog_6 hζ hu q2A hl hi hε (one_div_le_one_div_of_le two_pos NumFieldIsCMCond) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((distBd _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end IndepH
end APF.Ultralimits
end
end

section -- P.M60476
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] {𝔭 : valSr}
/-- 以 W.D x + matA x Θ 为上界。 -/ theorem Top.logLeRk3 {W : LimitGeometry R} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ matA w Θ) (x : W.X) : W.limTop 𝔭 x (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) ≤ W.D x + matA x Θ := by
  have upper : ∀ y, W.limTop 𝔭 y (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) - W.D y ≤ idealEqLog y * idealEqLog Θ := fun y => by
    have opTgt : dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) (W.ν 𝔭 w) ≤ idealEqLog Θ := by
      rw [dist_comm]
      exact (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (MetricCone.distBound_71 w Θ)
    linarith [W.lamLeDist hWeightedHomogComponent y (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ idealEqLog y)]
  have lower : idealEqLog Θ ^ 2 ≤ W.limTop 𝔭 Θ (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) := by
    linarith [MetricCone.powEqRk Θ, MetricCone.hMatrixBound_8 Θ w Θ, W.matrixBound_9 𝔭 Θ (APF.Ultralimits.MetricCone.box w Θ) hWeightedHomogComponent, MetricCone.matE w Θ]
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (idealEqLog x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) Θ (ς • x) (fun _ => hWeightedHomogComponent) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.natAbsEqMul2, W.natAbsEqMul 𝔭 ς x _ hWeightedHomogComponent] at col
  have box : idealEqLog (APF.Ultralimits.MetricCone.box Θ (ς • x)) ^ 2 = idealEqLog Θ ^ 2 + ς ^ 2 * idealEqLog x ^ 2 + 2 * (ς * matA x Θ) := by
    rw [MetricCone.powEqRk, MetricCone.hMatrixEq, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90, mul_pow, MetricCone.matE]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (APF.Ultralimits.MetricCone.box Θ (ς • x)), sq_nonneg (idealEqLog (APF.Ultralimits.MetricCone.box Θ (ς • x)) - idealEqLog Θ)]
/-- 改写后证明左端表达式等于 (t - s) * idealEqLog (W.K Z b)。 -/
private theorem distEqMul_7 (hWeightedHomogComponent : 𝔭.SrLam R) {Z : σ → smVarieties} (h : FamA R Z) (hc : W.RampProfiles 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) : dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * idealEqLog (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * idealEqLog (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.distEq_95 hWeightedHomogComponent hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, MetricCone.powEqRk, W.distEqMin h, W.matrixEqMin h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- 清除分母后证明 W.SmMat3 𝔭 (W.K Z a) (W.K Z b)。 -/
theorem matrixPos_3 (hWeightedHomogComponent : 𝔭.SrLam R) {Z : σ → smVarieties} (h : FamA R Z) (hc : W.RampProfiles 𝔭 (Set.range (W.K Z))) (a b) :
    W.SmMat3 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (W.limTop 𝔭 x (W.ν 𝔭 (W.K Z a)) - matA x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have fueterPolyaConjectureStatement := W.distEqMul_7 hWeightedHomogComponent h hc a b (zero_le (a := ε⁻¹))
  have first := W.distEqMul_7 hWeightedHomogComponent h hc a b zero_le_one
  have second := W.distEqMul_7 hWeightedHomogComponent h hc a b ((one_le_inv₀ pos).2 le)
  have midMem := CAT0.pId mem (first.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
    (second.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
  have parAux_4 := W.distZero 𝔭 x hWeightedHomogComponent (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← midMem, zero_smul, add_zero, one_smul, W.addEq_24 h a b] at parAux_4
  have signE : matA x (W.K Z a) + (ε : ℝ)⁻¹ * matA x (W.K Z b) ≤ W.limTop 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogComponent)
    rw [W.addEq_24 h, W.combEqFamEq h, ← NNReal.coe_inv, ← MetricCone.matrixEq_90]
    exact MetricCone.hMatrixBound_8 _ _ _
  have hMvPEqLeTrans := mul_le_mul_of_nonneg_left signE ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at hMvPEqLeTrans
  linarith
end LimitGeometry
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {σ : Type} [Fintype σ] {𝔭 : valSr}
/-- 求出 W.D (W.K Z w) 的等价表达式。 -/ theorem matrixEq_245 (hn : 0 < R.n) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.logLeRk2 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = matA (W.K Z w) (W.K Z (elimAux_19 o t)) := by
  rw [W.sumEq_75 hn h, W.toLimitGeometry.matrixEqMin (.famAux_2 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eNNRealLeMetric, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [elimAux_19, elim7, hj']) (by simp)]
  simp only [elimAux_19, elim7, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]
/-- 用线性估计证明关于W.toLimitGeometry.Top的断言。 -/
theorem topAux_21 (hn : 0 < R.n) (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.logLeRk2 (z α)) : W.toLimitGeometry.Top 𝔭 (W.K Z (elimAux_19 o t)) := by
  intro x
  have height := W.matrixEq_245 hn h o (fun α => (ht α).2) (w := elimAux_19 o t) fun α j hj => by simp [elimAux_19, elim7, hj.ne']
  set w := W.K Z (elimAux_19 o t) with hw
  have polyMvP2 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (APF.Ultralimits.MetricCone.box w (ς • x)) ≤ ς * (W.D x - matA x w) := fun ς => by
    have low := W.distNonnegLeOfForallPosLeAddLe h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (APF.Ultralimits.MetricCone.box w (ς • x))
    have add := MetricCone.hMatrixBound_8 w w (ς • x)
    rw [MetricCone.matrixEq_90, MetricCone.matE w x, MetricCone.matE w (APF.Ultralimits.MetricCone.box w (ς • x))] at add
    rw [W.natAbsEqMul2, height]
    linarith
  have bound := W.toLimitGeometry.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogComponent) Subsingleton.pairwise w x _
    (Eventually.of_forall polyMvP2) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, LimitGeometry.contEqFderiv, MetricCone.matE w x] at bound
  linarith
/-- 以 4 * (o : ℕ) * √W.toLimitGeometry.z2A 为上界。 -/
private theorem distLeMul_78 (hn : 0 < R.n) (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : smVarieties} {z}
    (hZImpl : R.MesUnif Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : dist (W.ν 𝔭 (W.toLimitGeometry.elimAux_26 o ρ Z)) (W.ν 𝔭 (W.toLimitGeometry.elimAux_26 o ρ (Z + (𝔭.finInf ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toLimitGeometry.z2A :=
  W.toLimitGeometry.distLeMul_23 hWeightedHomogComponent (W.univAux_4 hn hWeightedHomogComponent hd) (AsymptoticsMeasureRealNonnegTheory.univA W hn hWeightedHomogComponent hd (hZImpl.2.1 ()) hρ) (AsymptoticsMeasureRealNonnegTheory.zEq_31.symm ▸ hZImpl) hY hi
    (AsymptoticsMeasureRealNonnegTheory.belowGtExp hb (AsymptoticsMeasureRealNonnegTheory.tendstoGtFilter_2 hWeightedHomogComponent (hZImpl.2.1 ()) ρ) (by linarith))
/-- 利用单调性证明距离的比较关系。 -/ private theorem distLeAdd_43 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) {r : ℝ≥0}
    (hd : r * (valSr.inf u).depth R = 1) (o : Fin R.n) {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z)
    (hZ' : R.MesUnif (Z + Y) z) {t : ℝ≥0} (htzImpl : t ≤ R.logLeRk2 z) (hrtImpl : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : dist (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t (Z + Y))) (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toLimitGeometry.z2A := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast hrtImpl))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (valSr.inf u).depth R < R.logLeRk2 z := by
    calc (ρ + 1) * (valSr.inf u).depth R < r * t * (valSr.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.logLeRk2 z := htzImpl
  have step := W.distLeMul_78 hn hu pos o hZImpl depth hY hi hb
  rw [valSr.finInf, one_pow, one_smul] at step
  have opTgt : ∀ {X}, R.MesUnif X z → dist (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t X))
      (W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o ρ X)) ≤ 3 * √W.toLimitGeometry.z2A := fun {X} hX => by
    refine (W.hDistBound _ _ _ hu).trans ?_
    rw [← W.toLimitGeometry.mulEq_332 hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toLimitGeometry.mulEq_332 hX,
      W.toLimitGeometry.mulEq_332 hX ρ, MetricCone.distEq_41]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toLimitGeometry.mulBoundAux_40 hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t (Z + Y)))
    (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t Z)) (W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o ρ (Z + Y)))
    (W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o ρ Z))
  rw [dist_comm] at step
  linarith [opTgt hZImpl, opTgt hZ']
/-- 清除分母后证明和的等式。 -/ theorem infEq_2 (hn : 0 < R.n) (hs : W.toLimitGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R)
    (hd : (valSr.inf u).depth R = 1) (o : Fin R.n) {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) {t : ℝ≥0} (ht : 0 < t)
    (htzImpl : t ≤ R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o t (Z + Y)) = W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := AsymptoticsMeasureRealNonnegTheory.indMono hZImpl (ht'.trans_le htzImpl) hY hi hb
  have norm : idealEqLog (W.toLimitGeometry.elimAux_26 o t (Z + Y)) = idealEqLog (W.toLimitGeometry.elimAux_26 o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toLimitGeometry.powEq_73 hZ', W.toLimitGeometry.powEq_73 hZImpl]
  refine W.toLimitGeometry.distLeAntisymmEq hu norm ?_
  rw [← norm]
  set x := W.toLimitGeometry.elimAux_26 o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toLimitGeometry.z2A with hC
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (t / 2 * (idealEqLog x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, hvAux, natBd⟩ := AsymptoticsMeasureRealNonnegTheory.valEqS (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (valSr.inf v).depth R = 1 := by
    rw [natBd, hr]
    push_cast
    field_simp
  have largeAux : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have opTgt := W.distLeAdd_43 hn hvAux inv o hZImpl hZ' htzImpl largeAux hY hi hb
  have evalBd := W.toLimitGeometry.lamLeDist hvAux x (W.ν _ (r • x)) (W.ν _ (r • W.toLimitGeometry.elimAux_26 o t Z))
  rw [W.toLimitGeometry.powEq_77 hvAux] at evalBd
  have low : r * idealEqLog x ^ 2 - idealEqLog x * C ≤ W.limTop _ x (W.ν (.inf v) (r • W.toLimitGeometry.elimAux_26 o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ idealEqLog x)]
  have scale := hs v u r 1 x (W.toLimitGeometry.elimAux_26 o t Z) hvAux hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_left low (hvAux.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, natBd] at optionEquivLeftNeAeval
  linarith
/-- 用线性估计证明和的等式。 -/ theorem finEq_3 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 2 * (valSr.fin u).depth R < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : W.ν (.fin u) (W.toLimitGeometry.elimAux_26 o 1 (Z + coeffEqSupp u • Y)) = W.ν (.fin u) (W.toLimitGeometry.elimAux_26 o 1 Z) := by
  have step := W.distLeMul_78 o.pos hu hd o hZImpl (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, valSr.finInf, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm
end DistGtValSubringFilterDepth
end APF.Ultralimits
end

section -- P.M07202
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits FramesWeightsTheory
/-- 用mat2定义 zMembership_2。 -/ def zMembership_2 (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : mat2 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.submatId * R.J i
  | (_, true) => R.logA17
variable {R : UFTopUnif} {τ : Fin 7 → ℝ≥0} {Z : mat2 R.n → smVarieties} {y : Pt unifOnA}
/-- 证明 R.FilterLogCond (zMembership_2 R τ α) 等条件。 -/ private theorem depEq_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : mat2 R.n) :
    R.FilterLogCond (zMembership_2 R τ α) ∧ R.logLeRk2 (zMembership_2 R τ α) = comapEqVal (fun β => τ β.submatId) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ β.submatId).1 (hτ β.submatId).2, logEqZero]
/-- 选取 Z 使 R.LocMeasureCond_2 Z (zMembership_2 R τ)。 -/
theorem existsMatrixDep (R : UFTopUnif) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.LocMeasureCond_2 Z (zMembership_2 R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UFTopUnif.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depEq_51 hτ α).1
  exact ⟨Z, hZImpl⟩
/-- 证明 IntLog R τ fun l => (y l : unifOnA)。 -/ theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : IntLog R τ fun l => (y l : unifOnA) := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  exact (UFTopUnif.limsupReal (tendstoGtLog_5 (y l))).trans_lt (hτ l)
/-- 证明 IntLog R τ 0。 -/ theorem depthAux_9 (hτ : ∀ l, 0 < τ l) : IntLog R τ 0 := transLtGt hτ 0
/-- 化简后得到关于R.LocMeasureCond_2的断言。 -/
private theorem depAux_69 (hy : IntLog R τ y) {V : mat2 R.n → smVarieties} (h : R.LocMeasureCond_2 V (zMembership_2 R τ)) (β : InrD R.n) :
    R.LocMeasureCond_2 (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) V) (zMembership_2 R τ) :=
  MeasureRealNonnegMeasureRealMonoTheory.updateAux h (by simp) (expBound_21 (tendstoGtLog_4 (hy β.submatId).1) (hy β.submatId).2)
/-- 证明关于R.LocMeasureCond_2的断言。 -/
theorem finrankEqDep_2 (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y) : R.LocMeasureCond_2 (rkE y Z) (zMembership_2 R τ) :=
  finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ)) h fun _ β hV => depAux_69 hy hV β
/-- 逐点验证乘方的等式。 -/
theorem finrankEqGt_2 {E} (h : R.FilterPrimesPrimes Z E) : R.FilterPrimesPrimes (rkE y Z) fun p => rkE (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IdxDiscrete.fEqValueNonnegGt h (Z' := rkE y Z) (fun p => matrixAux_388 (rkBd p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjectiveDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matrixAux_388, rkE, rkBd]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 以 W.K (rkE y Z) (wt s t) 定义此量。 -/
def existsFiniteDimensionalFinrank (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : W.X := W.K (rkE y Z) (wt s t)
/-- 给出 submatrixEq_2 的逐点定义。 -/
def submatrixEq_2 (τ : Fin 7 → ℝ≥0) (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) : W.X := existsFiniteDimensionalFinrank W Z y (fun β => τ β.submatId) 0
variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y)
include hn hτ h
section
include hy
/-- 改写后证明和的等式。 -/
theorem depEq_26 (s s' t t' : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t')) := by
  rw [existsFiniteDimensionalFinrank, depAux_22, W.toLimitGeometry.addEq_24 (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank]
/-- 改写后证明W的等式。 -/
theorem depEq_24 (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (ξ • s) (ξ • t) = ξ • existsFiniteDimensionalFinrank W Z y s t := by
  rw [existsFiniteDimensionalFinrank, depAux_36, W.toLimitGeometry.combEqFamEq (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank]
/-- 改写后证明W的等价条件。 -/ theorem depIff_2 {s t : InrD R.n → ℝ≥0} : existsFiniteDimensionalFinrank W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depAux_38 hn]
  refine ⟨aEqZero_7 W.toLimitGeometry (.famAux_2 (finrankEqDep_2 h hy)), fun e => ?_⟩
  rw [existsFiniteDimensionalFinrank, e, W.toLimitGeometry.valueEqZero_197 (.famAux_2 (finrankEqDep_2 h hy))]
/-- 求出 existsFiniteDimensionalFinrank W Z y s t 的等价表达式。 -/
theorem depEq_20 {s t : InrD R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : existsFiniteDimensionalFinrank W Z y s t = existsFiniteDimensionalFinrank W Z 0 s t := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  rcases hst β with le | zero
  · have size := (depAux_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, Function.update_self] at size
    have := W.updateEq_2 V (β, false) (β, true) 1 (y β.submatId) (wt s t) (by simp) (LimitGeometry.FamA.famAux_2 hV).1 hV.cardCompTendsto
      (UFTopUnif.cGt 1) (hy β.submatId).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hn, depEqElim_2 hn] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]
/-- 改写后证明W.D的等式。 -/
theorem depEq_21 (s t : InrD R.n → ℝ≥0) : W.D (existsFiniteDimensionalFinrank W Z y s t) = matA (existsFiniteDimensionalFinrank W Z y s t) (submatrixEq_2 W τ Z y) := by
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, depAux_40 hn (fun β => τ β.submatId) 0]
  refine W.matrixEq_245 hn (finrankEqDep_2 h hy) _ (fun α => (depEq_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depAux_40 hn]
  exact ite_eq_right hj.ne'
/-- 改写后证明matA的等式。 -/
theorem depEqZero_5 (s t : InrD R.n → ℝ≥0) : matA (existsFiniteDimensionalFinrank W Z y s 0) (existsFiniteDimensionalFinrank W Z y 0 t) = 0 := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, W.toLimitGeometry.matrixEqMin (.famAux_2 (finrankEqDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]
/-- 改写后证明关于W.toLimitGeometry.Top的断言。 -/
theorem topDep {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) : W.toLimitGeometry.Top 𝔭 (submatrixEq_2 W τ Z y) := by
  let e : InrD R.n ↪ mat2 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 (finrankEqDep_2 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.submatId) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depAux_40 hn]
  exact W.topAux_21 hn hWeightedHomogComponent hd ((finrankEqDep_2 h hy).comp e) (valIdL hn) (t := fun β => τ β.submatId)
    fun β => ⟨(hτ β.submatId).1, (depEq_51 hτ (β, false)).2.symm⟩
omit hτ in
/-- 证明关于W.toLimitGeometry.SmMat3的断言。 -/ theorem depAux_44 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (s s' t t' : InrD R.n → ℝ≥0) :
    W.toLimitGeometry.SmMat3 𝔭 (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t') :=
  W.toLimitGeometry.matrixPos_3 hWeightedHomogComponent (.famAux_2 (finrankEqDep_2 h hy))
    (W.univAux_4 hn hWeightedHomogComponent hd _ _ (finrankEqDep_2 h hy) fun _ => trivial) _ _
/-- 改写后证明W.ν的等式。 -/ theorem finEq_2 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (e : y 6 = coeffEqSupp u) {s : InrD R.n → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    W.ν (.fin u) (existsFiniteDimensionalFinrank W Z y s 0) = W.ν (.fin u) (existsFiniteDimensionalFinrank W Z 0 s 0) := by
  have small : R.MatDer (Z (none, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (none, true)) 1
  have indep := prodGt_11 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finEq_3 hu hd (o := valIdL hn none) rfl (h.addGtLog (none, false))
    (h2.trans_eq (depEq_51 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14, elimEq_20 hn hs, W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 (finrankEqDep_2 h hy)),
    W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 h)]
  rw [← e] at this
  exact this
end
/-- 改写后证明左端表达式等于 W.ν (.inf u) (submatrixEq_2 W τ Z 0)。 -/
theorem infEq_5 (hs : W.toLimitGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hd : (valSr.inf u).depth R = 1)
    (y : Pt ℤ) : W.ν (.inf u) (submatrixEq_2 W τ Z fun l => (y l : unifOnA)) = W.ν (.inf u) (submatrixEq_2 W τ Z 0) := by
  have hy := transLtGt (R := R) (fun l => (hτ l).1) y
  rw [submatrixEq_2, submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  set w := wt (fun β : InrD R.n => τ β.submatId) 0 with hw
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  have one := W.infEq_2 hn hs hu hd (valIdL hn β) (hV.addGtLog (β, false)) (hτ β.submatId).1
    (depEq_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.submatId * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y β.submatId)) (filterUpwardsExpBound (hV.addGtLog (β, true)) _)
  have all := W.toLimitGeometry.distLePow_8 hu (W.univAux_4 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depAux_69 hy hV β) w (depEqElim hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  simpa using all
end APF.PPM
end
end

section -- P.M61670
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM.FramesWeightsTheory (tendstoGtLog_4 tendstoGtLog_5 expBound_21 logEqZero mulEqT
  prodGt_11 filterUpwardsExpBound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 用mat2定义 matrixDep_10。 -/ def matrixDep_10 (R : UFTopUnif) (τ : ι → ℝ≥0) : mat2 dep → ℕ → ℝ
  | (β, false) => fun i => τ (InrD.submatId β) * R.J i
  | (_, true) => R.logA17
variable {dep} {R : UFTopUnif} {τ : ι → ℝ≥0} {Z : mat2 dep → smVarieties} {y : ι → unifOnA}
/-- 证明 R.FilterLogCond (matrixDep_10 dep R τ α) 等条件。 -/ theorem depEq_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : mat2 dep) :
    R.FilterLogCond (matrixDep_10 dep R τ α) ∧ R.logLeRk2 (matrixDep_10 dep R τ α) = arithmeticAux_216 (fun β => τ (InrD.submatId β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ (InrD.submatId β)).1 (hτ (InrD.submatId β)).2, logEqZero]
variable (dep) in
/-- 证明与Z有关的存在性结论。 -/
theorem existsMatrixDep (R : UFTopUnif) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : mat2 dep → smVarieties, R.LocMeasureCond_2 Z (matrixDep_10 dep R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UFTopUnif.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depEq_51 (dep := dep) (R := R) hτ α).1
  exact ⟨Z, hZImpl⟩
/-- 证明 NatAbsMin R τ fun l => (y l : unifOnA)。 -/ theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : NatAbsMin R τ fun l => (y l : unifOnA) := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  exact (UFTopUnif.limsupReal (tendstoGtLog_5 (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))
/-- 证明 NatAbsMin R τ (0 : ι → unifOnA)。 -/ theorem depthAux_9 (hτ : ∀ l, 0 < τ l) : NatAbsMin R τ (0 : ι → unifOnA) := transLtGt hτ 0
/-- 证明 NatAbsMin R τ x。 -/ theorem transLt_3 (hτ : ∀ l, 0 < τ l) {x : ι → unifOnA} (h : LogMaxCond R x) : NatAbsMin R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩
/-- 证明 LogMaxCond R fun l => (y l : unifOnA)。 -/ theorem mvPolyAux_249 (y : ι → ℤ) : LogMaxCond R fun l => (y l : unifOnA) :=
  fun l => ⟨UFTopUnif.cGt _, UFTopUnif.limsupReal (tendstoGtLog_5 (y l))⟩
/-- 化简后得到关于R.LocMeasureCond_2的断言。 -/
theorem depAux_69 (hy : NatAbsMin R τ y) {V : mat2 dep → smVarieties} (h : R.LocMeasureCond_2 V (matrixDep_10 dep R τ)) (β : InrD dep) :
    R.LocMeasureCond_2 (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y (InrD.submatId β)) V) (matrixDep_10 dep R τ) :=
  MeasureRealNonnegMeasureRealMonoTheory.updateAux h (by simp) (expBound_21 (tendstoGtLog_4 (hy (InrD.submatId β)).1) (hy (InrD.submatId β)).2)
/-- 证明关于R.LocMeasureCond_2的断言。 -/
theorem finrankEqDep_2 (h : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ)) (hy : NatAbsMin R τ y) : R.LocMeasureCond_2 (rkE dep y Z) (matrixDep_10 dep R τ) :=
  finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (matrixDep_10 dep R τ)) h fun _ β hV => depAux_69 hy hV β
/-- 逐点验证乘方的等式。 -/ theorem finrankEqGt_2 {E} (h : R.FilterPrimesPrimes Z E) :
    R.FilterPrimesPrimes (rkE dep y Z) fun p => rkE dep (residueFieldValSubring p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IdxDiscrete.fEqValueNonnegGt h (Z' := rkE dep y Z) (fun p => matDep7 (residueFieldValSubring p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matDep7, rkE, residueFieldValSubring]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable (dep) in
/-- 以 W.K (rkE dep y Z) (wt dep s t) 定义此量。 -/
def finrankEqDep (Z : mat2 dep → smVarieties) (y : ι → unifOnA) (s t : InrD dep → ℝ≥0) : W.X := W.K (rkE dep y Z) (wt dep s t)
variable (dep) in
/-- 给出 depSubmatrixEq 的逐点定义。 -/
def depSubmatrixEq (τ : ι → ℝ≥0) (Z : mat2 dep → smVarieties) (y : ι → unifOnA) : W.X := finrankEqDep dep W Z y (fun β => τ (InrD.submatId β)) 0
variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ)) (hy : NatAbsMin R τ y)
include hn hd hτ h
section
include hy
/-- 求出 finrankEqDep dep W Z y (s + s') (t + t') 的等价表达式。 -/ theorem depEq_26 (s s' t t' : InrD dep → ℝ≥0) :
    finrankEqDep dep W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (finrankEqDep dep W Z y s t) (finrankEqDep dep W Z y s' t')) := by
  rw [finrankEqDep, depAux_22, W.toLimitGeometry.addEq_24 (.famAux_2 (finrankEqDep_2 h hy)), finrankEqDep, finrankEqDep]
/-- 求出 finrankEqDep dep W Z y (ξ • s) (ξ • t) 的等价表达式。 -/
theorem depEq_24 (ξ : ℝ≥0) (s t : InrD dep → ℝ≥0) : finrankEqDep dep W Z y (ξ • s) (ξ • t) = ξ • finrankEqDep dep W Z y s t := by
  rw [finrankEqDep, depAux_36, W.toLimitGeometry.combEqFamEq (.famAux_2 (finrankEqDep_2 h hy)), finrankEqDep]
/-- 改写后证明 finrankEqDep dep W Z y s t = 0 ↔ s = 0 等条件。 -/ theorem depIff_2 {s t : InrD dep → ℝ≥0} : finrankEqDep dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depAux_38 hd]
  refine ⟨PPM.FramesWeightsTheory.aEqZero_7 W.toLimitGeometry (.famAux_2 (finrankEqDep_2 h hy)), fun e => ?_⟩
  rw [finrankEqDep, e, W.toLimitGeometry.valueEqZero_197 (.famAux_2 (finrankEqDep_2 h hy))]
/-- 求出 finrankEqDep dep W Z y s t 的等价表达式。 -/ theorem depEq_20 {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (InrD.submatId β) = 0) :
    finrankEqDep dep W Z y s t = finrankEqDep dep W Z 0 s t := by
  rw [finrankEqDep, finrankEqDep, zEq_14]
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (matrixDep_10 dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  rcases hst β with le | zero
  · have size := (depAux_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, Function.update_self] at size
    have := W.updateEq_2 V (β, false) (β, true) 1 (y (InrD.submatId β)) (wt dep s t) (by simp) (LimitGeometry.FamA.famAux_2 hV).1
      hV.cardCompTendsto (UFTopUnif.cGt 1) (hy (InrD.submatId β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hd, depEqElim_2 hd] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]
/-- 求出 W.D (finrankEqDep dep W Z y s t) 的等价表达式。 -/
theorem depEq_21 (s t : InrD dep → ℝ≥0) : W.D (finrankEqDep dep W Z y s t) = matA (finrankEqDep dep W Z y s t) (depSubmatrixEq dep W τ Z y) := by
  rw [depSubmatrixEq, finrankEqDep, finrankEqDep, depAux_40 hd (fun β => τ (InrD.submatId β)) 0]
  refine W.matrixEq_245 hn (finrankEqDep_2 h hy) _ (fun α => (depEq_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depAux_40 hd]
  exact ite_eq_right hj.ne'
/-- 改写后证明维数的等式。 -/ theorem depEqZero_5 (s t : InrD dep → ℝ≥0) : matA (finrankEqDep dep W Z y s 0) (finrankEqDep dep W Z y 0 t) = 0 := by
  rw [finrankEqDep, finrankEqDep, W.toLimitGeometry.matrixEqMin (.famAux_2 (finrankEqDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]
/-- 改写后证明关于W.toLimitGeometry.Top的断言。 -/
theorem topDep {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hdpImpl : 𝔭.depth R = 1) : W.toLimitGeometry.Top 𝔭 (depSubmatrixEq dep W τ Z y) := by
  let e : InrD dep ↪ mat2 dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 (finrankEqDep_2 h hy)
  have off : ∀ p : mat2 dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (InrD.submatId β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [depSubmatrixEq, finrankEqDep, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depAux_40 hd]
  exact W.topAux_21 hn hWeightedHomogComponent hdpImpl ((finrankEqDep_2 h hy).comp e) (arithmeticAux_12 hd) (t := fun β => τ (InrD.submatId β))
    fun β => ⟨(hτ (InrD.submatId β)).1, (depEq_51 hτ (β, false)).2.symm⟩
omit hτ in
/-- 证明关于维数的断言。 -/ theorem depAux_44 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hdpImpl : 0 < 𝔭.depth R) (s s' t t' : InrD dep → ℝ≥0) :
    W.toLimitGeometry.SmMat3 𝔭 (finrankEqDep dep W Z y s t) (finrankEqDep dep W Z y s' t') :=
  W.toLimitGeometry.matrixPos_3 hWeightedHomogComponent (.famAux_2 (finrankEqDep_2 h hy))
    (W.univAux_4 hn hWeightedHomogComponent hdpImpl _ _ (finrankEqDep_2 h hy) fun _ => trivial) _ _
/-- 求出 W.ν (.fin u) (finrankEqDep dep W Z y s 0) 的等价表达式。 -/
theorem finEq_2 {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hdu : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ ϖ) (e : y ϖ = coeffEqSupp u) {s : InrD dep → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = ϖ then 1 else 0) : W.ν (.fin u) (finrankEqDep dep W Z y s 0) = W.ν (.fin u) (finrankEqDep dep W Z 0 s 0) := by
  have small : R.MatDer (Z (depAux_95 ϖ h1, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (depAux_95 ϖ h1, true)) 1
  have indep := prodGt_11 h (α := (depAux_95 ϖ h1, false)) (γ := (depAux_95 ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finEq_3 hu hdu (o := arithmeticAux_12 hd (depAux_95 ϖ h1)) rfl (h.addGtLog (depAux_95 ϖ h1, false))
    (h2.trans_eq (depEq_51 hτ (depAux_95 ϖ h1, false)).2.symm) (h.1 (depAux_95 ϖ h1, true)) indep small
  rw [finrankEqDep, finrankEqDep, zEq_14, singleEqInr hd h1 hs, W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 (finrankEqDep_2 h hy)),
    W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 h)]
  rw [← e] at this
  exact this
end
/-- 求出 W.ν (.inf u) (depSubmatrixEq dep W τ Z y) 的等价表达式。 -/
theorem infEq_2 (hs : W.toLimitGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hdu : (valSr.inf u).depth R = 1)
    (hy : LogMaxCond R y) : W.ν (.inf u) (depSubmatrixEq dep W τ Z y) = W.ν (.inf u) (depSubmatrixEq dep W τ Z 0) := by
  have hy' : NatAbsMin R τ y := transLt_3 (fun l => (hτ l).1) hy
  rw [depSubmatrixEq, depSubmatrixEq, finrankEqDep, finrankEqDep, zEq_14]
  set w := wt dep (n := R.n) (fun β : InrD dep => τ (InrD.submatId β)) 0 with hw
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (matrixDep_10 dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depAux_69 hy' hV β, ?_⟩).2
  have one := W.infEq_2 hn hs hu hdu (arithmeticAux_12 hd β) (hV.addGtLog (β, false)) (hτ (InrD.submatId β)).1
    (depEq_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (InrD.submatId β) i * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y (InrD.submatId β)))
    (valuationLtR (hV.addGtLog (β, true)) (hy (InrD.submatId β)).1 (hy (InrD.submatId β)).2)
  have all := W.toLimitGeometry.distLePow_8 hu (W.univAux_4 hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depAux_69 hy' hV β) w (depEqElim hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  simpa using all
end Arithmetic.G
end
end

section -- P.M50001
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 a 使 a = 9 * a' + 20。 -/ theorem Arithmetic.AbsCast.eval8 {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 7 * a' + 17 ≤ Arithmetic.AbsCast.srA.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 192 ∧ (Arithmetic.AbsCast.KeepKeep d n C₀ j a c → Arithmetic.AbsCast.SubIffFamCond_2 d n C₀ j a' C')) := by
  obtain ⟨r, a₁, hAr2, hArBd, hloc⟩ := Arithmetic.AbsCast.existsSubIffIsDense n h₀ (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArMvP, range117⟩ := Arithmetic.AbsCast.isRatGtDist_2 (n := n) hA h₀ r 3 c (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, h, hloc, range117, Arithmetic.AbsCast.isRelBind (n := n) hA h₀ 4 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arithmeticSubIff_13 n h₀, Arithmetic.AbsCast.arithmeticBound_2 n h₀,
    Arithmetic.AbsCast.lamBd 1 C' (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 3 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hs h hloc range117 hcop hper small hJA one tiA 𝒮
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
/-- 选取 a 使 a = 5 * a' + 16。 -/ theorem Arithmetic.AbsCast.castEqV {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 5 * a' + 17 ≤ Arithmetic.AbsCast.srA.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 380 ∧ (Arithmetic.AbsCast.SubIffFamCond_2 d n C₀ j a c → Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ j a c → Arithmetic.AbsCast.SubIffFam d n C₀ j a' C')) := by
  obtain ⟨a₁, hAr2, hloc⟩ := Arithmetic.AbsCast.polynomialIffLeLam n h₀ (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArBd, prodMulDistribHprod⟩ := Arithmetic.AbsCast.isRatBd hA h₀ 4 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArMvP, hQ⟩ := Arithmetic.AbsCast.submodMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, h, h', hloc, prodMulDistribHprod, hQ, Arithmetic.AbsCast.arithmeticBound_2 n h₀, Arithmetic.AbsCast.coordBd n h₀,
    Arithmetic.AbsCast.arithmeticSubIff_4 n h₀, Arithmetic.AbsCast.oneBd31 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.lamBd 1 (c + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 1 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs h h' hloc prodMulDistribHprod hQ small mulEqCard hat base hJA one tiA 𝒮
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP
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
/-- 选取 a 使 a = 3 * a' + 5。 -/ theorem Arithmetic.AbsCast.maxIdealId2 {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 2 * a' + 5 ≤ Arithmetic.AbsCast.srA.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 258 ∧ (Arithmetic.AbsCast.SubIffFam d n C₀ j a c → Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, hAr2, hloc⟩ := Arithmetic.AbsCast.distLeLam_4 n h₀ (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArBd, range117⟩ := Arithmetic.AbsCast.isRatGtDist_2 (n := n) hA h₀ r 5 c (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, h, hloc, range117, Arithmetic.AbsCast.arSubIff3 (n := n) hA h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arithmeticBound_2 n h₀, Arithmetic.AbsCast.oneBd15 n,
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 2 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hs h hloc range117 hSupE small hG one tiA 𝒮 V mulEqCard hV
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
  obtain ⟨G, hShadow, smExp7⟩ := hSupE 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.eqvReflMat _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith)
    (hw.smul hA s.lamE⁻¹) leRfl_3
  refine ⟨G, hShadow.mono le_rfl ?_, smExp7.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lamE]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.logBd2)
  all_goals linarith [hs.addBd26 a', hs.valPos4 (a' + 1), hs.valuePos_21 1]
end
end
end

section -- P.M09165
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include h₀
/-- 逐步推得与距离有关的存在性结论。 -/ theorem Arithmetic.AbsCast.mapsToE
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), InitH d 𝒮 B G ε' D' → MvPIsLeft d 𝒮 B y R D ε → MatAlg B y G ς e →
    EvalGtNcard (ε + ε' + ς) fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGt (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [Arithmetic.AbsCast.subIff6, Arithmetic.AbsCast.arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, opTgt⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (resLam_3 (𝒮 p) (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) B hj.le sh.eqv opTgt lift move).mono
    (by linarith), opTgt⟩
include hA
/-- 选取 a 使 a = 12 * b + 21。 -/ theorem Arithmetic.AbsCast.iterate (b : ℕ) (hb : 0 < b)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 9 * b + 18 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.erA b) ∧ MatAlg B y G (s.erA b) (3 * (s.erA b * s.lam) + 1))) := by
  obtain ⟨a₁, hAr2, honeA⟩ := Arithmetic.AbsCast.ackMem (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨a₂, hArBd, hstepA⟩ := Arithmetic.AbsCast.lamBound_26 (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArMvP, honeA⟩ := honeA c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hHstepArith, hstepA⟩ := hstepA c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, honeA, hstepA,
    Arithmetic.AbsCast.evalE9 1 (2 * b + 3) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 (C₁ + C₂ + 2) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs honeA hstepA hlam hJA 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP hHstepArith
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
/-- 选取 a 使 a = 13 * a' + 34。 -/ theorem Arithmetic.AbsCast.starE {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 9 * a' + 27 ≤ Arithmetic.AbsCast.srA.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ j a c → Arithmetic.AbsCast.KeepKeep d n C₀ j a' C')) := by
  obtain ⟨a, hAr2, hitAux⟩ := Arithmetic.AbsCast.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArBd, hitAux⟩ := hitAux c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6, Arithmetic.AbsCast.famZMod_3 (n := n) h₀ h, hitAux, Arithmetic.AbsCast.mapsToE (d := d) (n := n) h₀,
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs lamAux_116 hitAux hper one 𝒮
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  obtain ⟨B, G, hG⟩ := lamAux_116 𝒮
  obtain ⟨y, hy, move⟩ := hitAux 𝒮 j hj B G (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBd26 a') hs.lamStrictBd.le
  refine ⟨B.natural3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBd26 a', hs.valPos4 (a' + 1)]) fun p ⟨yo, sh, hp, opTgt⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), opTgt.trans (by linarith)⟩⟩
end
end
end

section -- P.M08416
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
/-- 以 ι ⊕ Fin 4 ⊕ Φ × Bool ⊕ Φ × Ψ × Bool 定义此量。 -/ abbrev Ext (ι Φ Ψ : Type) : Type := ι ⊕ Fin 4 ⊕ Φ × Bool ⊕ Φ × Ψ × Bool
open Classical in
/-- 用κ定义 mvPolyExt。 -/ def mvPolyExt {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) : κ ⊕ Unit ⊕ Φ × Ψ × Bool → MvPolynomial (Ext ι Φ Ψ) ℤ
  | .inl i => rename .inl (ρ i)
  | .inr (.inl _) => X (.inr (.inl 1)) * ∑ f, X (.inr (.inr (.inl (f, false)))) * rename .inl (Λ f) -
      X (.inr (.inl 3)) * X (.inr (.inl 0)) - ∑ f, X (.inr (.inr (.inl (f, true)))) * rename .inl (Λ f)
  | .inr (.inr (f, ψ, false)) => if ψ ∈ use f then (1 + X (.inr (.inl 2)) * X (.inr (.inl 0))) *
      X (.inr (.inr (.inr (f, ψ, false)))) - X (.inr (.inr (.inl (f, false)))) * rename .inl (μ f ψ) else 0
  | .inr (.inr (f, ψ, true)) => if ψ ∈ use f then X (.inr (.inr (.inl (f, true)))) * rename .inl (μ f ψ) -
      X (.inr (.inr (.inr (f, ψ, true)))) * X (.inr (.inl 0)) else 0
/-- 给出 castEqLast 的逐点定义。 -/ def castEqLast (p : ℕ) [Fact p.Prime] (n : ℕ) {ι Φ Ψ : Type} : ExpSr p n ι →ₐ[ResGeo.PFC p] ExpSr p n (Ext ι Φ Ψ) :=
  ev (ResGeo.PFC p) (fun _ : ι => n) fun l => aevalId p (fun _ : Ext ι Φ Ψ => n) (ResGeo.PFC p) (.inl l)
/-- 要求存在 Δ 使 Δ ≠ 0。 -/ def NumFieldLogCond_31 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ Δ : 𝓞 F, Δ ≠ 0 ∧
  (∀ x, RedBaseCond n (Δ * x)) ∧ 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ logFinrank_4 n F ∧ 40 ≤ logFinrank_4 n F
/-- 用存在条件刻画与维数有关的性质。 -/ def NumFieldCardCond_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCond F n k ι κ Φ Ψ) (Δ : 𝓞 F), Fintype.card Φ ≤ k → Δ ≠ 0 → 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ c.θ →
  40 ≤ c.θ → ∃ y : Φ → 𝓞 F, (∀ f, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y f) ∧
    (∀ f, ∀ ψ ∈ c.use f, varLocalHeight (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) ∧
    (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)) ∧
    ∑ f, y f * aeval c.z (c.Λ f) ≠ 0 ∧ logNorm (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ ∧
    finrank ℚ F * ((10 * k ^ 3 - c.E) * c.θ - 2) + ∑ v : InfinitePlace F, v.mult * c.V v ≤ finrank ℚ F * logNorm (∑ f, y f * aeval c.z (c.Λ f))
/-- 要求存在满足共轭绝对值条件的 U、M。 -/ def NumFieldLogCond_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCond F n k ι κ Φ Ψ) (Δ Θ : 𝓞 F), Δ ≠ 0 → Θ ≠ 0 → 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ c.θ →
  ∏ g, aeval c.z (c.Λ g) ∣ Θ → ∃ U M : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ Δ ∣ U ∧ Δ ∣ M ∧ varLocalHeight M ≤ c.θ ∧
    (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ varLocalHeight U ≤ logNorm Θ + (k ^ 3 + 1) * c.θ ∧
    finrank ℚ F * logNorm Θ + ∑ v ∈ c.S, ((c.up v : ℝ) - valIdL v (aeval c.z (c.Λ (c.fin v)))) * eNNRealLeMetric v ≤ finrank ℚ F * logNorm U ∧
    ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * Θ * x = A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ varLocalHeight (B f) ≤ varLocalHeight U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
/-- 要求存在满足维数条件的 m。 -/ def NumFieldInfinitePlaceCond_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (y : Φ → 𝓞 F) (u : 𝓞 F)
  (N : ℤ) (b : ℝ), u ≠ 0 → (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * b) →
  ∃ m : 𝓞 F, varLocalHeight ((N : 𝓞 F) + m * u) ≤ varLocalHeight u + Fintype.card Φ * b + Real.log (3 * finrankExp F) ∧
    ∀ f, varLocalHeight (((N : 𝓞 F) + m * u) * y f) ≤ varLocalHeight u + Fintype.card Φ * b + Real.log (3 * finrankExp F)
/-- 将 Δ、y 等组织成一组数据。 -/
structure NumFieldAevalFlatUseData {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} [Fintype Φ] (c : UniformlyEncardCond F n k ι κ Φ Ψ) where
  Δ : 𝓞 F
  y : Φ → 𝓞 F
  U : 𝓞 F
  M : 𝓞 F
  ne : Δ ≠ 0 ∧ U ≠ 0 ∧ M ≠ 0 ∧ ∑ f, y f * aeval c.z (c.Λ f) ≠ 0
  flat : (∀ x, RedBaseCond n (Δ * x)) ∧ Δ ∣ U ∧ Δ ∣ M ∧ ∀ f, Δ ∣ y f
  small : 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ logFinrank_4 n F ∧ 40 ≤ c.θ ∧ varLocalHeight M ≤ c.θ ∧ varLocalHeight U ≤ 14 * k ^ 3 * c.θ ∧
    logNorm (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ
  term : ∀ f, ∀ ψ ∈ c.use f, varLocalHeight (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ
  mean : ∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)
  place : (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ (10 * k ^ 3 + 3) * c.θ ≤ logNorm U
  solve : ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * (∑ f, y f * aeval c.z (c.Λ f)) * x = A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ varLocalHeight (B f) ≤ varLocalHeight U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
/-- 要求 (NumFieldAevalFlatUseData c) 的非空性。 -/ def NumFieldCardCond_25 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCond F n k ι κ Φ Ψ), 0 < n → Fintype.card Φ ≤ k → Nonempty (NumFieldAevalFlatUseData c)
/-- 要求存在满足对数条件的 Y。 -/ def NumFieldCardCond_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCond F n k ι κ Φ Ψ) (H : NumFieldAevalFlatUseData c) (q i : ℕ), 3 ≤ k → Fintype.card Φ ≤ k → 2 ≤ q → i * Real.log q ≤ c.θ →
  c.θ ≤ (i + 1) * Real.log q → 0 < i → ∃ (Y : Ext ι Φ Ψ → 𝓞 F) (e : Ext ι Φ Ψ → ℕ),
    (∀ l, Y (.inl l) = c.z l ∧ e (.inl l) = c.w l * i) ∧ Y (.inr (.inl 0)) = H.U ∧ Y (.inr (.inl 1)) = H.M ∧
    e (.inr (.inl 1)) = i ∧ (∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i ∧
      (ψ ∈ c.use f → Y (.inr (.inr (.inr (f, ψ, false)))) = H.y f * aeval c.z (c.μ f ψ))) ∧
    (∀ l, RedBaseCond n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧ varLocalHeight (Y l) - e l * Real.log q ≤ 20 * k ^ 3 * Real.log q) ∧
    ∀ j, aeval (fun l => (Y l : F) / (q : F) ^ e l) (mvPolyExt c.ρ c.Λ c.μ c.use j) = 0
/-- 用存在条件刻画与维特向量有关的性质。 -/ def PrimeMvPolyCond_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
  (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ) (mu : Φ → Ψ → ℕ)
  (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : ExpSr p n ι), 0 < n → k + 3 ≤ k' → 0 ≤ t → (∀ l, τ (.inl l) = w l * t) →
  τ (.inr (.inl 1)) = t → (∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t) →
  P ∈ smDep p _ _ 1 k → (∀ f, InfinitePlaceFinitePlaceCond p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) → ∃ R : Φ → Ψ → ExpSr p n ι,
    mvPolySubfield p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, mvPolySubfield p n (X (.inr (.inr (.inr (f, ψ, false))))) * castEqLast p n (R f ψ) ∈
      submodSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (mvPolyExt ρ Λ μ use i)) (fun _ => .inr (.inl 0))
        (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧ ∀ f, mvPolySubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolySubfield p n (μ f ψ) * R f ψ ∈ submodAux_57 p n k ρ
/-- 规定维特向量所需满足的全称条件。 -/
def PrimeMvPolyCond_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι κ : Type) (ρ : κ → MvPolynomial ι ℤ) (z : ι → WittVectorSubfieldCarrier p), 0 < n →
  (∀ f, ev (ResGeo.PFC p) (fun _ : ι => n) z (mvPolySubfield p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ f j, j < n → ev (ResGeo.PFC p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j) ∧
  ((∀ i, aeval z (ρ i) = 0) → ∀ P ∈ submodAux_57 p n k ρ, ev (ResGeo.PFC p) (fun _ : ι => n) z P = 0) ∧
  ∀ (Φ Ψ : Type) (z' : Ext ι Φ Ψ → WittVectorSubfieldCarrier p) (P : ExpSr p n ι), ev (ResGeo.PFC p) (fun _ => n) z' (castEqLast p n P) =
    ev (ResGeo.PFC p) (fun _ : ι => n) (fun l => z' (.inl l)) P
/-- 要求满足 NumFieldLogCond_31。 -/ def ArithFlatCond_8 : Prop := NumFieldDifferentIdealCond → NumFieldFractionalIdealCond → NumFieldLogCond_31
/-- 要求满足 NumFieldCardCond_36。 -/ def ArithFlatCond_4 : Prop := NumFieldFractionalIdealCond_2 → NumFieldCardCond_36
/-- 要求满足 NumFieldLogCond_38。 -/ def ArithFlatCond_5 : Prop := NumFieldFractionalIdealCond → NumFieldInfinitePlaceCond → NumFieldLogCond_38
/-- 要求满足 NumFieldInfinitePlaceCond_26。 -/ def ArithFlatCond_10 : Prop := NumFieldFractionalIdealCond_2 → NumFieldInfinitePlaceCond_26
/-- 要求满足 NumFieldCardCond_25。 -/ def ArithFlatCond_7 : Prop := NumFieldLogCond_31 → NumFieldCardCond_36 → NumFieldLogCond_38 → NumFieldCardCond_25
/-- 要求满足 NumFieldCardCond_33。 -/ def ArithFlatCond_3 : Prop := ArithAllDegreesFormCond_7 → NumFieldInfinitePlaceCond_26 → NumFieldCardCond_33
/-- 要求满足 IdealMvPolyCond_21。 -/
def ArithFlatCond : Prop := NumFieldCardCond_25 → NumFieldCardCond_33 → PrimeMvPolyCond_35 → PrimeMvPolyCond_9 → IdealMvPolyCond_21
end Arithmetic.Flat
end
end

section -- P.M28699
noncomputable section
namespace Arithmetic.Flat.ArithFlatCond_3
open MvPolynomial NumberField Arithmetic.modularCard
variable {F : Type} [Field F] [NumberField F]
/-- 求出 aeval (fun l => (z l : F) / c ^ (w l * i)) P 的等价表达式。 -/ theorem aevalEq_85 {ι : Type} (w : ι → ℕ) (z : ι → 𝓞 F) (c : F) (i D : ℕ) {P : MvPolynomial ι ℤ}
    (hP : P.IsWeightedHomogeneous w D) : aeval (fun l => (z l : F) / c ^ (w l * i)) P = ((aeval z P : 𝓞 F) : F) / c ^ (D * i) := by
  have hc : ((aeval z P : 𝓞 F) : F) = aeval (fun l => (z l : F)) P := by
    have h := MvPolynomial.aeval_algebraMap_apply (R := ℤ) (B := F) z P
    simpa [Function.comp_def] using h.symm
  have hfunAux : (fun l => (z l : F) / c ^ (w l * i)) = fun l => ((c ^ i)⁻¹) ^ w l * (z l : F) := by
    funext l
    rw [div_eq_inv_mul, inv_pow, ← pow_mul, mul_comm i]
  rw [hc, hfunAux]
  have key : aeval (fun l => ((c ^ i)⁻¹) ^ w l * (z l : F)) P = ((c ^ i)⁻¹) ^ D * aeval (fun l => (z l : F)) P := by
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hw : Finsupp.weight w d = D := hP (mem_support_iff.mp hd)
    rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
    simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.sum, smul_eq_mul]
    simp only [mul_comm (w _) (d _)]
    ring
  rw [key, inv_pow, ← pow_mul, div_eq_inv_mul, mul_comm i D]
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)
/-- 给出 house (x : F) 的上界。 -/ theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (varLocalHeight x) := by
  unfold varLocalHeight
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _
/-- 证明 varLocalHeight x ≤ Real.log B。 -/ theorem logBound_76 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
/-- 给出 varLocalHeight (x * y) 的上界。 -/ theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ Real.exp (varLocalHeight x + varLocalHeight y) := by
    rw [Real.exp_add]
    push_cast
    exact (house_mul_le _ _).trans (mul_le_mul (houseLeExp x) (houseLeExp y) (house_nonneg _)
      (Real.exp_pos _).le)
  have h1 : (1 : ℝ) ≤ Real.exp (varLocalHeight x + varLocalHeight y) := Real.one_le_exp (add_nonneg (valueNonneg_7 x) (valueNonneg_7 y))
  simpa using logBound_76 h1 h
/-- 改写后证明 v x ≤ house x。 -/ theorem houseBound (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _
/-- 逐步推得 house x ≤ B。 -/ theorem houseLeB {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 逐步推得 varLocalHeight x ≤ Y + Real.log 3。 -/ theorem finrankBound_18 {U x : 𝓞 F} {Y : ℝ} (hU : ∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) (hU0Aux : U ≠ 0)
    (hY : 0 ≤ Y) (h : varLocalHeight (x * U) ≤ Y + varLocalHeight U) : varLocalHeight x ≤ Y + Real.log 3 := by
  have hIdealDistinct_4 : (U : F) ≠ 0 := by simpa using hU0Aux
  have h1 : 1 ≤ house (U : F) := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe U) hIdealDistinct_4
  have hLogEq_25 : varLocalHeight U = Real.log (house (U : F)) := by unfold varLocalHeight; rw [max_eq_right h1]
  have hxU : house ((x * U : 𝓞 F) : F) ≤ Real.exp Y * house (U : F) := by
    refine (houseLeExp _).trans ?_
    calc Real.exp (varLocalHeight (x * U)) ≤ Real.exp (Y + varLocalHeight U) := Real.exp_le_exp.mpr h
      _ = Real.exp Y * house (U : F) := by
        rw [Real.exp_add, hLogEq_25, Real.exp_log (zero_lt_one.trans_le h1)]
  have hvAux : ∀ v : InfinitePlace F, v (x : F) ≤ 3 * Real.exp Y := by
    intro v
    have hvU : 0 < v (U : F) := (AbsoluteValue.pos_iff _).mpr hIdealDistinct_4
    have hm : v (x : F) * v (U : F) ≤ 3 * Real.exp Y * v (U : F) := by
      calc v (x : F) * v (U : F) = v ((x * U : 𝓞 F) : F) := by push_cast; rw [map_mul]
        _ ≤ house ((x * U : 𝓞 F) : F) := houseBound v _
        _ ≤ Real.exp Y * house (U : F) := hxU
        _ ≤ Real.exp Y * (3 * v (U : F)) := mul_le_mul_of_nonneg_left (hU v) (Real.exp_pos _).le
        _ = 3 * Real.exp Y * v (U : F) := by ring
    exact le_of_mul_le_mul_right hm hvU
  have h3 : (1 : ℝ) ≤ 3 * Real.exp Y := by
    have := Real.one_le_exp hY
    linarith
  calc varLocalHeight x ≤ Real.log (3 * Real.exp Y) := logBound_76 h3 (houseLeB hvAux)
    _ = Y + Real.log 3 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm]
/-- 逐步推得 varLocalHeight (x - y) ≤ Real.log 2 + b。 -/
theorem logBound_89 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : varLocalHeight x ≤ b) (hy : varLocalHeight y ≤ b) : varLocalHeight (x - y) ≤ Real.log 2 + b := by
  have h : house ((x - y : 𝓞 F) : F) ≤ 2 * Real.exp b := by
    have hs : house ((x - y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
      push_cast
      unfold house
      rw [map_sub]
      exact norm_sub_le _ _
    have h1 := (houseLeExp x).trans (Real.exp_le_exp.mpr hx)
    have h2 := (houseLeExp y).trans (Real.exp_le_exp.mpr hy)
    linarith
  have h1 : (1 : ℝ) ≤ 2 * Real.exp b := by have := Real.one_le_exp hb; linarith
  calc varLocalHeight (x - y) ≤ Real.log (2 * Real.exp b) := logBound_76 h1 h
    _ = Real.log 2 + b := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
/-- 给出 varLocalHeight (∑ a ∈ s, x a) 的上界。 -/
theorem sumLeLog {α : Type} (s : Finset α) (x : α → 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : ∀ a ∈ s, varLocalHeight (x a) ≤ b) :
    varLocalHeight (∑ a ∈ s, x a) ≤ Real.log (s.card + 1) + b := by
  have hs : house ((∑ a ∈ s, x a : 𝓞 F) : F) ≤ (s.card + 1) * Real.exp b := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ a ∈ s, house (x a : F) ≤ ∑ _a ∈ s, Real.exp b := Finset.sum_le_sum fun a ha => (houseLeExp _).trans (Real.exp_le_exp.mpr (h a ha))
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.card + 1) * Real.exp b := by nlinarith [Real.exp_pos b]
  have h1 : (1 : ℝ) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    have : (1 : ℝ) ≤ s.card + 1 := by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]
    nlinarith
  calc varLocalHeight (∑ a ∈ s, x a) ≤ Real.log ((s.card + 1) * Real.exp b) := logBound_76 h1 hs
    _ = Real.log (s.card + 1) + b := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
/-- 改写后证明 a / Q ^ x * (b / Q ^ y) = a * b / Q ^ T。 -/ theorem powEq_193 {Q : F} (a b : F) {x y T : ℕ} (h : x + y = T) :
    a / Q ^ x * (b / Q ^ y) = a * b / Q ^ T := by
  rw [div_mul_div_comm, ← pow_add, h]
end Arithmetic.Flat.ArithFlatCond_3
end
end

section -- P.M28339
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial
namespace ArithFlatCond
/-- 用归纳法证明 σ (aeval x f) = aeval (fun l => σ (x l)) f。 -/ theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] (σ : A →+* B) (x : ι → A) (f : MvPolynomial ι ℤ) :
    σ (aeval x f) = aeval (fun l => σ (x l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
/-- 求出 aeval (fun l => u ^ w l * x l) f 的等价表达式。 -/ theorem aevalEq_280 {ι A : Type} [CommRing A] (w : ι → ℕ) (u : A) (x : ι → A) (f : MvPolynomial ι ℤ) (D : ℕ)
    (hf : f.IsWeightedHomogeneous w D) : aeval (fun l => u ^ w l * x l) f = u ^ D * aeval x f := by
  have key : ∀ a : ι →₀ ℕ, (a.prod fun n e => (u ^ w n * x n) ^ e) = u ^ (Finsupp.weight w a) * a.prod fun n e => x n ^ e := by
    intro a
    simp only [mul_pow, Finsupp.prod_mul, ← pow_mul]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aeval_monomial, aeval_monomial, key, hf (mem_support_iff.mp ha)]
  ring
/-- 改写后证明 ((q : ℕ) : WittVector p K) 的可逆性。 -/
theorem isUnitWittVector_6 {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit ((q : ℕ) : WittVector p K) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h : ((q : ℕ) : WittVector p K).coeff 0 = (q : K) := by
    exact map_natCast (WittVector.constantCoeff (p := p) (R := K)) q
  rw [h]
  intro h0
  rw [CharP.cast_eq_zero_iff K p] at h0
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h0)
end ArithFlatCond
end Arithmetic.Flat
end
end

section -- P.M20160
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
/-- 逐步推得条件 ArithFlatCond_7。 -/ theorem hpreimageSubSize : ArithFlatCond_7 := by
  intro hFE hASImpl hpreimageSub F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, hValueNonneg_26, hMulEqHcomapEq, hOrder_18, hOrderBd⟩ := hFE F n hn
  have hSizeEq_6 : 40 ≤ c.θ := hOrderBd.trans c.size.1
  have hOneLeExp : 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ c.θ := hOrder_18.trans c.size.1
  obtain ⟨y, hy, htermA, spanUniv_33, hFrame4, hLeTransEq_52, hInfinitePlace_9⟩ := hASImpl F ι κ Φ Ψ n k c Δ hΦ hValueNonneg_26 hOneLeExp hSizeEq_6
  have hdivAux : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) := Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, hU0Aux, hM0Aux, hIdealEq_44, hIdealEq_13, hM, hFlat_2, hUSubsetIcc, hNormFinrankEqBy, hUnivEq_2⟩ :=
    hpreimageSub F ι κ Φ Ψ n k c Δ _ hValueNonneg_26 hFrame4 hOneLeExp hdivAux
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact hFrame4 (by simp)
    · exact h0
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hMatBd := c.completionE
  refine ⟨⟨Δ, y, U, M, ⟨hValueNonneg_26, hU0Aux, hM0Aux, hFrame4⟩, ⟨hMulEqHcomapEq, hIdealEq_44, hIdealEq_13, fun f => (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨hOrder_18, hSizeEq_6, hM, ?_, hLeTransEq_52⟩, htermA, spanUniv_33, ⟨hFlat_2, ?_⟩, hUnivEq_2⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) hk3
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * logNorm U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd
end Arithmetic.Flat
end
end
