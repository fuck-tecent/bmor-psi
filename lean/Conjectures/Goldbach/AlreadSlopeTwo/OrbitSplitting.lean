import Conjectures.Goldbach.AlreadSlopeTwo.HouseAndTraceBounds3
import Conjectures.Goldbach.AlreadSlopeTwo.HouseAndTraceBounds4
import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds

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

/-! 拆分轨道中的点，追踪映射前后的距离与维数。 对不同素数处的剩余几何统一选取点与约化映射。 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 -/

section -- P.M44795
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ : Type}
/-- 选取 g 使 moveVar g E = E'。 -/ theorem mulEqFderiv [Fintype Γ] {E E' : MSS → Γ} (h : LocU E) (h' : LocU E') : ∃ g : MixRen, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
/-- 逐点验证 moveVar g E = E。 -/ theorem locEqZ {g : MixRen} {Z : MSS → Γ} {E : MSS → Δ} (h : DetBy E Z) (hg : moveVar g Z = Z) : moveVar g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)
variable {K : Type} [Field K] {W : GsGeo K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}
/-- 改写后证明 DistSm δ x y。 -/ theorem sumA3 {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (h : LocU (pairV E E'))
    (hd : dist (APF.RMA.box (x (fun ω => E ω + E' ω)) (y E')) (APF.RMA.box (x E) (y E')) ≤ δ) : DistSm δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := mulEqFderiv h hF
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hEImpl, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + E' ω := (hi.mvPDvdEval hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hEImpl] at hd
  exact hd
/-- 改写后证明 IndepDist δ x X' f (y X')。 -/ theorem hiHX [Fintype Δ] {x : (MSS → Γ) → W.M.F} {y : (MSS → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : MSS → Γ} {X : MSS → Δ} (h : LocU (pairV E X))
    (hd : dist (APF.RMA.box (x (fun ω => E ω + f (X ω))) (y X)) (APF.RMA.box (x E) (y X)) ≤ δ) (X' : MSS → Δ) (hX' : LocU X') :
    IndepDist δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := mulEqFderiv h (indepIff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + f (X ω) := (hi.mvPDvdEval hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd
/-- 给出 dist (g • stabProj Z v) (stabProj Z v) 的上界。 -/
theorem distBound_70 {g : MixRen} {Z : MSS → Δ} (h : DetBy Z (moveVar g Z)) (h' : DetBy (moveVar g Z) Z) (v : W.M.F) :
    dist (g • stabProj Z v) (stabProj Z v) ≤ dist (g • v) v := by
  rw [loc3, ← projMonoEq h h']
  simpa [stabProj] using (CAT0.lipschitzProj ((smMatCl Z).1.projSmul (smMatCl Z).2)).dist_le_mul (g • v) v
/-- 证明 StabFix Z (stabProj Z v)。 -/ theorem smMat11 (Z : MSS → Δ) (v : W.M.F) : StabFix Z (stabProj Z v) := (projE (smMatCl Z).1 (smMatCl Z).2 v).1
/-- 证明 StabFix Z (c • x)。 -/ theorem smMat7 {Z : MSS → Δ} {x : W.M.F} (hx : StabFix Z x) (c : ℝ≥0) : StabFix Z (c • x) := (smMatCl Z).1.smul c x hx
end APF.ResGeo.InjNat
end
end

section -- P.M35359
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
open Classical in
/-- 用存在条件刻画与对数有关的性质。 -/ def resAtTop {A : AGG} (d : ArakDeg A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop) : Prop :=
  ∀ (n C₀ : ℕ) (C₁ : ℝ), 10 ≤ C₀ → ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ C : ℕ, ∀ᶠ J : ℝ in atTop, ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') → ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ExpSr (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ, (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MSS → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → MesUnif J z L →
        ∃ (y : A.M.F) (suppLeLog : Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * winMass ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (suppLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E : MSS → ZMod ((p : ℕ) ^ n)) (I : Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I → sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5
end APF.ResGeo
end
end

section -- P.M00955
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
section Exact
variable {L : Type*} [CRL L]
/-- 逐步推得 StepH z R ↔ z.LowS R。 -/ private theorem absoluteIffTopLeIffAnti {z : L2F L} {R : ℝ} : StepH z R ↔ z.LowS R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
/-- 给出 max (|t| - a) 0 ^ 2 的上界。 -/ private theorem absoluteMaxLePow5 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
/-- 以 Real.exp (-t) 为上界。 -/ private theorem absolutePowLeExp6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
/-- 由双向不等式得到 dist x (x.truncate a) ≤ s.tiA c。 -/ theorem Arithmetic.AbsCast.distBd23 (c : ℕ)
    (hAddLeAr : 4 * c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * radius x ≤ a → dist x (x.truncate a) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.lamBd 1 (4 * c) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd] with s ⟨ht, hl, hJA⟩ hJcAux ⟨_, _, tiA, _⟩ L _ x a hx ha hσ
  clear hAddLeAr
  have hAlgNeZero : 0 < s.lam := by linarith
  have hJ0Aux : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := iffEqZeroDist.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (valNN x))
    have range : StepH x (0 : ℝ≥0) := zero ▸ ⟨L2F.constEqTop2 (by simp), fun _ => L2F.constEqBot3⟩
    rw [range.lamE2, dist_self]
    exact (tiA c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiA c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * radius x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ := hx.dist15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact absolutePowLeExp6 ht pos (valNN x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log hJ0Aux]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJcAux
    _ = s.tiA c ^ 2 := by rw [Sc.tiA, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : GsGeo K}
end Model
end
end
end

section -- P.M88227
namespace Arithmetic.AllDegreesForm
/-- 由 code 推出 CodeDenominatorFiniteCodeData。 -/ theorem codeInlDerivative : CodeDenominatorFiniteCodeData where
  code := finrankFinrankPos_11
  inlDerivative := valueNonnegFinrank arithmeticAllDegreesForm_25 finrankFinrankPos_10 arithmeticAllDegreesForm_20 houseKey (houseAux finrankFinrankPos_8)
  denominator := mvPolyAux_241
  finite := arithmeticAllDegreesForm_24
  infinite := hsizeFinrankBound
  kernel := singleHkMatrixCast
  matrixCard := indicatorEqFinrank
  dualAux_3 := expHP
  extend := hsHr
  value := hbFrame
  generators := liftFinsuppAux
  mvPolyNorm := hdiffPos basisFinrankTraceEq arithmeticAllDegreesForm_21 mvPolyAux_293
  maximal := arithmeticAllDegreesForm_26
  codeAux := hsurjMvPoly
  power := hsurjHdiff
  symbol := sizeLog
  codeAux_2 := eqZeroOrPosAbsurd_3
  suppIdeal := arithmeticAllDegreesForm_23
  hkConstantCoeff := germAux_2
  presentation := arithmeticAllDegreesForm_22
  data := unfoldOneBound
/-- 由 dualValue_2 推出 NumFieldIndicatorEq。 -/ theorem dualValue : NumFieldIndicatorEq := dualValue_2 codeInlDerivative
end Arithmetic.AllDegreesForm
end

section -- P.M62856
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {K : Type} [Field K] [Infinite K]
section Sums
variable {M : FMS.{0} K} {hM : M.mass = 1} {L : SubHom M hM} {u : ℕ → L2F L.S} {R D : ℝ}
/-- 证明 StepH (0 : L2F S) 0。 -/ theorem negNonposTransLt {S : Type*} [CRL S] : StepH (0 : L2F S) 0 :=
  ⟨L2F.constEqTop2 neg_zero.le, fun _ ha => L2F.constEqBot3 ha⟩
/-- 化简后得到 L.evalEq_14 s 0 = 0。 -/ theorem evalEqEqZero (L : SubHom M hM) (s : K) : L.evalEq_14 s 0 = 0 := by simpa using L.evalEqEq_8 s 0 0
/-- 化简后得到 L.stepSub_2 0 = 0。 -/ theorem valueEqZero_279 (L : SubHom M hM) : L.stepSub_2 0 = 0 := by simpa using L.mulEq_109 0 0
/-- 用归纳法证明 StepH (succBoxMem u k) (k * R) 等条件。 -/
theorem stepCondNeStepSub (hR : 0 ≤ R) (hu : ∀ l, StepH (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) (k : ℕ) :
    StepH (succBoxMem u k) (k * R) ∧ L.stepSub_2 (succBoxMem u k) ≠ ∞ ∧ (L.stepSub_2 (succBoxMem u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [succBoxMem, valueEqZero_279] using negNonposTransLt
  | succ k ih =>
    have hValueEqZero_15 : 0 ≤ k * R := by positivity
    have dg := toRealDistinct (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [succBoxMem, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}
/-- 以 k * ε 为上界。 -/ theorem distLeMul_55 (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepH (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    mulExpect (fun i => dist (L.evalEq_14 (ν i) (succBoxMem u k)) (succBoxMem (fun l => L.evalEq_14 (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [succBoxMem, evalEqEqZero, mulExpect]
  | succ k ih =>
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := stepCondNeStepSub hR hu k
    have step := distBound_147 (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.stepSub_2 (succBoxMem u k)).toReal + (L.stepSub_2 (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((sqrtLeSqrtExpectLeExpectLe (fun _ => dist_nonneg) fun i => ?_).trans (addBound_235 _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (APF.RMA.box (L.evalEq_14 (ν i) (succBoxMem u k)) (L.evalEq_14 (ν i) (u k))) _).trans (add_le_add le_rfl ?_)
    simpa [succBoxMem] using distBd (L.evalEq_14 (ν i) (succBoxMem u k)) (L.evalEq_14 (ν i) (u k))
      (succBoxMem (fun l => L.evalEq_14 (ν i) (u l)) k) (L.evalEq_14 (ν i) (u k))
/-- 改写后证明 L.stepSub_2 (spanList u N) ≠ ∞ 等条件。 -/ theorem stepSubDistinct_2 (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepH (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.stepSub_2 (spanList u N) ≠ ∞ ∧ (L.stepSub_2 (spanList u N)).toReal ≤ D ∧
    mulExpect (fun i => dist (L.evalEq_14 (ν i) (spanList u N)) (spanList (fun l => L.evalEq_14 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := stepCondNeStepSub hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [spanList, L.mulEq_109, L.evalEqEq_8, RMA.distE, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [mulEq_335 (by positivity), inv_mul_le_iff₀ hN']
  exact distLeMul_55 hν hπ hR hu hε₀ hε le_rfl
end Sums
variable {W : GsGeo K}
/-- 改写后证明与Ψ有关的存在性结论。 -/ theorem subEqApp (L : SubHom W.M W.mass) (g : MixRen) : ∃ Ψ : L2F L.S → L2F L.S,
    (∀ ζ s, L.evalEq_14 s (Ψ ζ) = g • L.evalEq_14 s ζ) ∧ (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ (∀ ζ R, StepH ζ R → StepH (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : L2F L.S), 0 ≤ ϑ →
      L.StepSubSubalgebraEndCond ν ϑ z ζ → L.StepSubSubalgebraEndCond ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.appSub_2 (W.act.hom g) (W.act.hom g⁻¹) (W.rank_act g) (W.rank_act g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩
variable [W.IsDense] {Γ Δ : Type} {E : MSS → Γ} {Z : MSS → Δ}
omit [Infinite K] in
/-- 以 radius (APF.RMA.box x z) ^ 2 / N 为上界。 -/
theorem distLePow_45 {arRoth : ℕ → MSS → Γ} {g : ℕ → MixRen} (h : SmRight Z arRoth g) (hi : Indep (arRoth 0) Z) {x z : W.M.F}
    (hN : IsPolar x) (hx : StabFix (arRoth 0) x) (hz : StabFix Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (spanList (fun l => g l • (APF.RMA.box x z)) N) z ^ 2 ≤ radius (APF.RMA.box x z) ^ 2 / N := by
  have fix : StabFix (pairV Z (arRoth 0)) (APF.RMA.box x z) := smMatGt (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (distLeTendsto h fix).1 N hN₀
  rwa [projMatEq hi (fun _ _ e => e) hN hx hz, vId5 hz] at mean
/-- 选取 ζ 使 L.stepSub_2 ζ ≠ ∞。 -/ theorem finEqRk [Fintype Γ] (L : SubHom W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x ptSm z : ι → W.M.F} {ξ : L2F L.S} (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hValuePos_4 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : LocU E) (hi : Indep E Z) (hx : ∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ dist (ptSm i) (x i) ≤ τ) (hz : ∀ i, StabFix Z (z i))
    (hA : ∀ i, radius (APF.RMA.box (ptSm i) (z i)) ≤ A) (h : L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ) (hξ : StepH ξ R) {N : ℕ}
    (hN : 0 < N) (hInfinitePlaceNonneg : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.stepSub_2 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.stepSub_2 ζ ≠ ∞ ∧
      L.subalgebraEnd_2 ν ϑ z ζ ≤ L.subalgebraEnd_2 ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨arRoth, g, rfl, hArAddGt⟩ := addGt11 hE hi
  choose Ψ ev dg range _ using fun l => subEqApp L (g l)
  obtain ⟨fin, hFinFib, fib⟩ := stepSubDistinct_2 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have hDistBoundEq : ∀ i, dist (APF.RMA.box (x i) (z i)) (APF.RMA.box (ptSm i) (z i)) ≤ τ := fun i =>
    (distBd _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have triA : completionE L ν z (spanList (fun l => Ψ l ξ) N) ≤ completionE L ν (fun i => (APF.RMA.box (ptSm i) (z i))) ξ + (τ + κ + ε) := by
    refine (addBound_106 (add_nonneg hτ hInfinitePlaceNonneg) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : radius (APF.RMA.box (x i) (z i)) ≤ A + τ := by linarith [distBound_65 (APF.RMA.box (x i) (z i)) (APF.RMA.box (ptSm i) (z i)), hDistBoundEq i, hA i]
    have oneInf : dist (spanList (fun l => g l • (APF.RMA.box (x i) (z i))) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((distLePow_45 hArAddGt hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) hInfinitePlaceNonneg).2
      gcongr
      exact valNN _
    have prodEqCard : dist (spanList (fun l => g l • (APF.RMA.box (x i) (z i))) N) (spanList (fun l => L.evalEq_14 (ν i) (Ψ l ξ)) N) ≤
        τ + dist (APF.RMA.box (ptSm i) (z i)) (L.evalEq_14 (ν i) ξ) := distBound_113 _ _ _ (by positivity) fun l _ => by
      rw [ev, dist_smul]
      linarith [dist_triangle (APF.RMA.box (x i) (z i)) (APF.RMA.box (ptSm i) (z i)) (L.evalEq_14 (ν i) ξ), hDistBoundEq i]
    beta_reduce
    linarith [dist_triangle4_left (spanList (fun l => g l • (APF.RMA.box (x i) (z i))) N) (spanList (fun l => L.evalEq_14 (ν i) (Ψ l ξ)) N) (z i)
      (L.evalEq_14 (ν i) (spanList (fun l => Ψ l ξ) N)), dist_comm (L.evalEq_14 (ν i) (spanList (fun l => Ψ l ξ) N))
      (spanList (fun l => L.evalEq_14 (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (valueNonneg_81 _) triA 2
  have cross := mul_le_mul_of_nonneg_right (completionEqLeToReal h hValuePos_4 hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have hMulLeMulOfNonnegLeftEq_53 := mul_le_mul_of_nonneg_left hFinFib hValuePos_4
  rw [subalgebraEndEqCompletionEq, subalgebraEndEqCompletionEq]
  linarith
end APF.ResGeo.InjNat
end
end

section -- P.M72481
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K} [W.IsDense] {L : SubHom W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : MSS → Γ} {Z : MSS → Δ}
/-- 用多项式估计证明 d ≤ B * P。 -/ private theorem dLeMul {ϑ P d B : ℝ} (hP : 0 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right hValuePos_4 hd]
/-- 用多项式估计证明 (a + b + 3) ^ 2 ≤ 100 * (m + 1)。 -/ private theorem powLeAdd_21 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
/-- 以 100 * (m + 1) 为上界。 -/ theorem distLeAdd_8 {π P τ ϑ R m : ℝ} {N : ℕ} {x ptSm z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ mvPolyAux_1018 ξ : L2F L.S}
    (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hRP : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : LocU E) (hi : Indep E Z)
    (hx : ∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ τ) (n₀ : IsPolar x₀) (f₀ : StabFix E x₀)
    (hz : ∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) (hχ : StepH χ R) (fin : L.stepSub_2 χ ≠ ∞)
    (stepSub_4 : ϑ * (L.stepSub_2 χ).toReal ≤ 1) (opTgt : ∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) (distLeMul2 : dist (L.evalEq_14 c₀ χ) x₀ ≤ 3)
    (h₀ : L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018) (r₀ : StepH mvPolyAux_1018 R) (submoduleMatrixEvalIdentity : ∀ c, StabFix Z (L.evalEq_14 c mvPolyAux_1018))
    (h : L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ) (r : StepH ξ (2 * R)) :
    dist (L.evalEq_14 c₀ ξ) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have hLeTransEq_21 : 0 ≤ ϑ := by nlinarith
  have isSymm32 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (valNN _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aevalEqAeval : ∀ i, radius (z i) ≤ P := fun i => ((hz i).2.1.filterLeB W.mass).1.trans hRP
  have hR : 0 ≤ R := (valNN _).trans ((hz i₀).2.1.filterLeB W.mass).1
  have hPointSubmodEq_5 : ∀ i, radius (APF.RMA.box (ptSm i) (z i)) ≤ 2 * P := fun i => by
    linarith [spanLeCard (ptSm i) (z i), ((hx i).2.2.1.filterLeB W.mass).1, aevalEqAeval i]
  have hENNRealEq_7 := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg stepSub_4
  have d₀ := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg (completionEqLeToReal h₀ hLeTransEq_21 aevalEqAeval).2
  have d := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg (completionEqLeToReal h hLeTransEq_21 hPointSubmodEq_5).2
  have drop : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolyAux_1018).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := evalEqZero3 (β := 7 / 2) hν hLeTransEq_21 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := ptSm) (fun i => by
    linarith [dist_triangle_right (ptSm i) (L.evalEq_14 (ν i) χ) (x i), (hx i).2.2.2, opTgt i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, hLow_2, low⟩ := finEqRk L (κ := 3 * τ) (ε := τ) hν hπ hLeTransEq_21 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) hPointSubmodEq_5 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) isSymm32 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (APF.RMA.box χ mvPolyAux_1018) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (toRealDistinct hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ hLow_2
    nlinarith [sq_nonneg (dist ζ mvPolyAux_1018)]
  have fib := distLePow_14 hν hR hχ fin r₀ h₀.1 (mBound_10 h₀ hLeTransEq_21 fun i => (hz i).2.2) opTgt distLeMul2
    (fun i => (matE _ _).trans (matEqZero3 hi (hx i).1 (hx i).2.1 (submoduleMatrixEvalIdentity _)))
    ((matE _ _).trans (matEqZero3 hi n₀ f₀ (submoduleMatrixEvalIdentity _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (powLeAdd_21 hm close (fib.trans (by linarith)))
  have last : dist (APF.RMA.box (L.evalEq_14 c₀ χ) (L.evalEq_14 c₀ mvPolyAux_1018)) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ≤ 3 :=
    (distBd _ _ _ _).trans (by simpa using distLeMul2)
  linarith [dist_triangle4 (L.evalEq_14 c₀ ξ) (L.evalEq_14 c₀ (APF.RMA.box χ mvPolyAux_1018)) (APF.RMA.box (L.evalEq_14 c₀ χ) (L.evalEq_14 c₀ mvPolyAux_1018)) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)),
    L.distBound_40 c₀ ξ (APF.RMA.box χ mvPolyAux_1018), dist_comm ξ (APF.RMA.box χ mvPolyAux_1018)]
end APF.ResGeo.InjNat
end
end

section -- P.M27192
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K}
/-- 以 δ 为上界。 -/ theorem distBound_69 (L : SubHom W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    (g : MixRen) {z z' : ι → W.M.F} {ξ finIdx : L2F L.S} (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (h' : L.StepSubSubalgebraEndCond ν ϑ z' finIdx) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, UnivFilterH ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, StepH (z i) R) (c : K) : dist (g • L.evalEq_14 c ξ) (L.evalEq_14 c finIdx) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := InjNat.subEqApp L g
  obtain ⟨ζ, hζ, -⟩ := L.exMatIsUnit hν pos hR hπ (fun i => g • z i) fun i => (stepH3 (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ hValuePos_4 h hζ]
  exact (L.distBound_40 c ζ finIdx).trans ((hζ.evalBd h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
/-- 改写后证明 StabFix Z (L.evalEq_14 c ξ)。 -/
theorem submodMatrix_47 (L : SubHom W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    {Z : MSS → Γ} {z : ι → W.M.F} (hz : ∀ i, StabFix Z (z i)) {ξ : L2F L.S} (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (c : K) :
    StabFix Z (L.evalEq_14 c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := InjNat.subEqApp L g
  rw [← ev, ← push ν ϑ z ξ ξ hValuePos_4 h (by simpa only [hz _ g hg] using h)]
/-- 清除分母后证明 20 ≤ s.lam 等条件。 -/ private theorem lamBound_30 (c : ℕ) : ∀ᶠ s : Sc in subIff2, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.tiA (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.tiA (c + 1) ^ 2 := by
  filter_upwards [cLeLam 20, cBd 1, lamBd 64 (14 * c + 6)] with s hl hJ₁ hJA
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
/-- 以 100 * (m + 1) 为上界。 -/ theorem split (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : MSS → Γ) (Z : MSS → Δ) (x ptSm z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ mvPolyAux_1018 ξ : L2F L.S),
    UnivFilterH ν s.J⁻¹ → s.tiA c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → LocU E → Indep E Z →
    (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ s.tiA (c + 1)) → IsPolar x₀ → StabFix E x₀ →
    (∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) → StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalEq_14 c₀ χ) x₀ ≤ 3 →
    L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018 → StepH mvPolyAux_1018 R → L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ → StepH ξ (2 * R) →
    dist (L.evalEq_14 c₀ ξ) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [lamBound_30 c] with s ⟨hl, hJA, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x ptSm z x₀ c₀ χ mvPolyAux_1018 ξ
    hν hValuePos_4 hR _ hE hi hx n₀ f₀ hz hχ fin stepSub_4 opTgt distLeMul2 h₀ r₀ h r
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
end APF.ResGeo
end
end

section -- P.M75852
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
/-- 给出 dist (g • x) x 的上界。 -/ theorem distBound_51 {X : Type} [MetricSpace X] [MulAction MixRen X] [IsIsometricSMul MixRen X] (g : MixRen) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]
section
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K} {ι Δ : Type} [Fintype ι]
/-- 要求以 δ + D 为上界。 -/ def LowAct (L : SubHom W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : MSS → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : MSS → Γ) (x ptSm : ι → W.M.F) (x₀ : W.M.F) (χ : L2F L.S) (g : MixRen) (δ : ℝ),
    LocU E → Indep E Z → (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ τ) → IsPolar x₀ →
    StabFix E x₀ → StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 → (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) →
    dist (L.evalEq_14 0 χ) x₀ ≤ 3 → (∀ i, dist (g • (APF.RMA.box (ptSm i) (z i))) (APF.RMA.box (ptSm i) (z i)) ≤ δ) →
    dist (g • (APF.RMA.box x₀ u)) (APF.RMA.box x₀ u) ≤ δ + D
end
/-- 清除分母后证明 0 < s.tiA 16 等条件。 -/ theorem lamPos_2 : ∀ᶠ s : Sc in subIff2, 0 < s.tiA 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiA 16 := by
  filter_upwards [cLeLam 1, lamBd 4 21] with s hl hJA
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.tiA; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiA 16 := by rw [Sc.tiA, inv_pow]; field_simp; ring
/-- 逐步推得半径的比较关系。 -/ theorem arithmeticSubIff_11 : ∀ᶠ s : Sc in subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : MSS → Δ)
    (z : ι → W.M.F) (mvPolyAux_1018 : L2F L.S), UnivFilterH ν s.J⁻¹ → (∀ i, StabFix Z (z i) ∧ StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCond ν (s.tiA 16) z mvPolyAux_1018 → StepH mvPolyAux_1018 (s.lam ^ 5) →
    LowAct L ν (s.tiA 16) (s.lam ^ 5) (s.tiA 17) (20 * √(m + 1)) Z z (L.evalEq_14 0 mvPolyAux_1018) := by
  filter_upwards [split 16, lamPos_2, cLeLam 1] with s hs ⟨hValuePos_4, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z mvPolyAux_1018 hν hz h₀ r₀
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
end APF.ResGeo.InjNat
end
end

section -- P.M54683
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : MSS → ZMod q} {Z : MSS → Θ}
/-- 证明 LocU (mvPPoly2 X fun ω => f (Z ω)) 等条件。 -/ theorem indepGt_7 (hX : LocU X) (hi : Indep X Z) (f : Θ → ℤ) :
    LocU (mvPPoly2 X fun ω => f (Z ω)) ∧ Indep (mvPPoly2 X fun ω => f (Z ω)) Z := hi.mvPDvdEval hX fun c => Equiv.addRight (f c : ZMod q)
omit [NeZero q] in
/-- 化简后得到DetBy的等式。 -/ theorem injGt (f : Θ → ℤ) : DetBy (mvPPoly2 X fun ω => f (Z ω)) (pairV X Z) := fun _ _ e => by
  simp only [mvPPoly2, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
/-- 证明 DetBy A (pairV A Z)。 -/ theorem smInj {A : MSS → Γ} : DetBy A (pairV A Z) := fun _ _ e => (Prod.mk.inj e).1
/-- 证明 DetBy Z (pairV A Z)。 -/ theorem smInj2 {A : MSS → Γ} : DetBy Z (pairV A Z) := fun _ _ e => (Prod.mk.inj e).2
/-- 证明 DetBy Z Z。 -/ theorem smInjSm : DetBy Z Z := fun _ _ e => e
end Vars
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} {Θ : Type} {X : MSS → ZMod q} {Z : MSS → Θ}
/-- 以 δ 为上界。 -/ theorem distBound_176 (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {X' : MSS → ZMod q} (hX' : LocU X')
    (hi' : Indep X' (pairV X Z)) {g : MixRen} (mvPolynomialInl : moveVar g X = fun ω => X ω + X' ω) (hLocEq_13 : moveVar g X' = X') (dualNumberModel_2 : moveVar g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : StabFix Z y) : dist (g • (APF.RMA.box (hiN η lam • entF W X') (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) y)))
      (APF.RMA.box (hiN η lam • entF W X') (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) y)) ≤ δ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  have zMemF : StabFix X' (hiN η lam • entF W X') := smMat7 (smMat3 hX'.1) _
  have exMatFull : moveVar g (mvPPoly2 X fun ω => f (Z ω)) = fun ω => (mvPPoly2 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun mvPolynomialInl ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun dualNumberModel_2 ω
    simp only [mvPPoly2, Function.comp, e₁, e₂, add_right_comm]
  rw [(dist3 hi' ((matH hX'.1).smul _) zMemF ((h.eqv.evalEqU hV).mono (injGt f)) (hy.mono smInj2)).2,
    isoWithEq, isoWithEq, zMemF g hLocEq_13, hy g dualNumberModel_2, h.eqv g _ hV, exMatFull]
  refine (distBd _ _ _ _).trans ?_
  rw [dist_self, add_zero, boxMidEqL, boxMidEqL _ (yo (mvPPoly2 _ _))]
  exact h.up _ _ (indepIff.2 ⟨hV, hX', (hi'.mono smInjSm (injGt f)).symm⟩)
/-- 逐点验证和的等式。 -/ theorem locGtLam (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : StabFix Z y) {L : SubHom W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : StabFix (pairV X Z) u) (hs : LowAct L ν ϑ R τ D (pairV X Z) (fun i => (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) u)
    {a : ℝ≥0} (ha : (hiN η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : MSS → ZMod q, LocU X' → hiN η lam * dist (entF W X') ((entF W X').truncate a) ≤ τ) :
    DistSm (δ + 2 * τ + D) (locA3 X (stabProj X u)) fun X => hiN η lam • entF W X := by
  obtain ⟨X', hX', hi'⟩ := isRatLeSqrt (ZMod q) (hX.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, dualNumberModel_2⟩ := locE5 hX (hi'.elimA hi).2 fun c => Equiv.addRight c.1
  have hLocEq_13 : moveVar g X' = X' := congrArg (Prod.fst ∘ ·) dualNumberModel_2
  set x := hiN η lam • entF W X'
  set ptSm := hiN η lam • (entF W X').truncate a
  have top2 : IsPolar x := (matH hX'.1).smul _
  have fix : StabFix X' x := smMat7 (smMat3 hX'.1) _
  have range : StepH ptSm R := ((stepH2 a _).smul _).mono ha
  have opTgt : dist ptSm x ≤ τ := by rw [RMA.distE, dist_comm]; exact clip X' hX'
  have exMatFull := hs X' (fun _ => x) (fun _ => ptSm) x (L.constantCoeffEq_2 ptSm) g (δ + 2 * τ) hX' hi' (fun _ => ⟨top2, fix, range, opTgt⟩)
    top2 fix ((L.stepCondIff 0).1 (by rwa [L.evalEqEqX])) (by simp [L.valueEqZero_192]) (by simp [L.valueEqZero_192])
    (fun _ => by rw [L.evalEqEqX]; linarith) (by rw [L.evalEqEqX]; linarith) fun i => by
      have hDistBoundEq := distBd ptSm (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y) x (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)
      rw [dist_self] at hDistBoundEq
      linarith [distBound_51 g (APF.RMA.box ptSm (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) (APF.RMA.box x (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)),
        distBound_176 h hX hi hX' hi' mvPolynomialInl hLocEq_13 (congrArg (Prod.snd ∘ ·) dualNumberModel_2) (f i) hy]
  have hLocEqAdd_4 : moveVar g (pairV X' X) = pairV X' fun ω => X ω + X' ω := funext fun ω => Prod.ext (congrFun hLocEq_13 ω) (congrFun mvPolynomialInl ω)
  have proj := (distBound_70 (g := g) (Z := pairV X' X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (APF.RMA.box x u)).trans exMatFull
  obtain ⟨eqv, self⟩ := eqvEqY hX (smMat11 X u)
  rw [distUEq hi' smInj top2 fix hu, isoWithEq, fix g hLocEq_13, ← self, eqv g X hX, mvPolynomialInl, boxMidEqL, boxMidEqL x] at proj
  exact sumA3 eqv (fun g E hE => by rw [smul_comm, locE g hE.1])
    (indepIff.2 ⟨hX, hX', (hi'.mono smInjSm smInj).symm⟩) proj
end APF.ResGeo.InjNat
end
end

section -- P.M78143
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ Θ : Type}
/-- 利用外延性证明 DetBy (pairV A B) Z。 -/ theorem zAux {Γ' : Type} {A : MSS → Γ} {B : MSS → Δ} {Z : MSS → Γ'} (hA : DetBy A Z) (hB : DetBy B Z) :
    DetBy (pairV A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)
/-- 改写后证明APF.RMA.box的等式。 -/ theorem submodMatrixMonoEq {K : Type} [Field K] {W : GsGeo K} [W.IsDense] {A : MSS → Γ} {B : MSS → Δ} {Z : MSS → Θ}
    (hA : Indep A (pairV B Z)) (hB : Indep B Z) {a b y d : W.M.F} (sumLeMul : IsPolar a) (fa : StabFix A a) (nb : IsPolar b)
    (fb : StabFix B b) (xEqZero : StabFix Z y) (fd : StabFix Z d) : (APF.RMA.box (APF.RMA.box a b) (APF.RMA.box y d)) = (APF.RMA.box (APF.RMA.box a y) (APF.RMA.box b d)) := by
  have modelAux_50 : StabFix (pairV B Z) b := fb.mono smInj
  have closeA : StabFix (pairV B Z) y := xEqZero.mono smInj2
  have hFiniteDimensionalEq_3 : StabFix (pairV B Z) d := fd.mono smInj2
  rw [← (dist3 hA sumLeMul fa modelAux_50 (smMatGt closeA hFiniteDimensionalEq_3)).2, ← (dist3 hA sumLeMul fa closeA (smMatGt modelAux_50 hFiniteDimensionalEq_3)).2,
    boxMidEqL y (APF.RMA.box b d), ← (dist3 hB nb fb fd xEqZero).2, boxMidEqL d]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η} {j : ℕ} {E₁ E₂ : MSS → ZMod (p ^ n)}
/-- 用APF.RMA.box定义 poly2。 -/ abbrev poly2 (T : TowerConstsAux W n lam η) (j : ℕ) (E₁ E₂ : MSS → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  (APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (hiN η lam • T.G j E₂))
omit [Fact p.Prime] in
/-- 证明 LocU (isHomMap E₁ E₂ s) 等条件。 -/ theorem indepAux_22 {Z : MSS → Θ} (h₁ : LocU E₁) (hi : Indep E₁ (pairV E₂ Z)) (s : ℤ) :
    LocU (isHomMap E₁ E₂ s) ∧ Indep (isHomMap E₁ E₂ s) (pairV E₂ Z) := hi.mvPDvdEval h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)
/-- 证明 LocU (pairV (isHomMap E₁ E₂ s) E₂)。 -/ theorem shiftMod (h : LocU (pairV E₁ E₂)) (s : ℤ) : LocU (pairV (isHomMap E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := indepIff.1 h
  obtain ⟨u, i⟩ := indepAux_22 h₁ (hi.mono smInjSm (zAux smInjSm smInjSm)) s
  exact indepIff.2 ⟨u, h₂, i.mono smInjSm smInj⟩
/-- 化简后得到 IsPolar (poly2 T j E₁ E₂ s) 等条件。 -/ theorem matrixCondPoly (hj : j < n) (h : LocU (pairV E₁ E₂)) (s : ℤ) :
    IsPolar (poly2 T j E₁ E₂ s) ∧ StabFix (pairV E₁ E₂) (poly2 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := indepIff.1 (shiftMod h s)
  have algMap5 := (T.hLt2 j hj).eqv.evalEqU u
  have sg16 := smMat7 ((T.eqvReflMat j hj.le).eqv.evalEqU h₂) (hiN η lam)
  refine ⟨(polyIffMat i ((T.hLt2 j hj).isCentered _ u) algMap5 sg16).2 (((T.eqvReflMat j hj.le).isCentered _ h₂).smul _),
    smMatGt (algMap5.mono fun _ _ e => ?_) (sg16.mono smInj2)⟩
  simp only [isHomMap, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} {X : MSS → ZMod q} {Z : MSS → Θ}
/-- 以 (x.val : ZMod (p ^ n)) 定义此量。 -/ abbrev rkBd (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))
/-- 以 δ + κ 为上界。 -/ theorem distLeAdd_30 (hj : j < n) (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {E : MSS → ZMod (p ^ n)} (hE : LocU E)
    (evenFm : DetBy E Z) (h₁ : LocU E₁) (h₂ : LocU E₂) (i₁ : Indep E₁ (pairV E₂ (pairV X Z))) (i₂ : Indep E₂ (pairV X Z))
    {g : MixRen} (g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω)) (g₂ : moveVar g E₂ = fun ω => E₂ ω + E ω)
    (dualNumberModel_2 : moveVar g (pairV X Z) = pairV X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : eventProb (fun ω => rkBd p n (X ω) + s * E ω ≠ rkBd p n (mvPPoly2 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (APF.RMA.box (poly2 T j E₁ E₂ s) (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (hiN η lam • T.G j E))))
      (APF.RMA.box (poly2 T j E₁ E₂ s) (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (hiN η lam • T.G j E))) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  obtain ⟨hL, iL⟩ := indepAux_22 h₁ i₁ s
  set V := mvPPoly2 X fun ω => f (Z ω)
  have fVA : DetBy V (pairV X Z) := injGt f
  have hAdjoinEq : DetBy E (pairV X Z) := fun _ _ e => evenFm _ _ (Prod.mk.inj e).2
  have iVImpl : Indep (isHomMap E₁ E₂ s) V := iL.mono smInjSm fun _ _ e => fVA _ _ (Prod.mk.inj e).2
  have q := T.hLt2 j hj
  have G := T.eqvReflMat j hj.le
  have xEqZero : StabFix (pairV X Z) (yo V) := (h.eqv.evalEqU hV).mono fVA
  have fd : StabFix (pairV X Z) (hiN η lam • T.G j E) := smMat7 ((G.eqv.evalEqU hE).mono hAdjoinEq) _
  have flat := (T.hLe_15 j hj.le).smul (hiN η lam) E₂ E (indepIff.2 ⟨h₂, hE, i₂.mono smInjSm hAdjoinEq⟩)
  rw [submodMatrixMonoEq iL i₂ (q.isCentered _ hL) (q.eqv.evalEqU hL) ((G.isCentered _ h₂).smul _) (smMat7 (G.eqv.evalEqU h₂) _) xEqZero fd,
    isoWithEq, isoWithEq, isoWithEq, xEqZero g dualNumberModel_2, fd g dualNumberModel_2, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (distBd _ _ _ _).trans ?_
  have shift := h.degEv V hV _ hL iVImpl
  have hL' : LocU fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω) := (iVImpl.mvPDvdEval hL fun c => Equiv.addRight (rkBd p n c)).1
  have opTgt := mod _ _ (hL.locA g) hL' (le_of_eq_of_le (congrArg eventProb (funext fun ω => ?_)) wrap)
  · have triA := distBd (T.q j (moveVar g (isHomMap E₁ E₂ s))) (yo V) (T.q j fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω)) (yo V)
    rw [dist_self] at triA ⊢
    linarith [dist_triangle (APF.RMA.box (T.q j (moveVar g (isHomMap E₁ E₂ s))) (yo V))
      (APF.RMA.box (T.q j fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω)) (yo V)) (APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (yo V))]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + rkBd p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : moveVar g (isHomMap E₁ E₂ s) ω = isHomMap E₁ E₂ s ω + (rkBd p n (X ω) + s * E ω) := by
      simp only [isHomMap, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]
omit [NeZero q] in
/-- 逐点验证距离的比较关系。 -/ theorem distBound_181 (hj : j < n) (h₁ : LocU E₁) (h₂ : LocU E₂) (i₁ : Indep E₁ (pairV E₂ (pairV X Z)))
    (i₂ : Indep E₂ (pairV X Z)) {g : MixRen} (g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω)) (mvPolynomialInl : moveVar g X = X)
    {u : W.M.F} (hu : StabFix (pairV X Z) u) :
    dist (APF.RMA.box (T.q j (fun ω => E₁ ω + rkBd p n (X ω))) (stabProj X u)) (APF.RMA.box (T.q j E₁) (stabProj X u)) ≤
      dist (g • (APF.RMA.box (poly2 T j E₁ E₂ 0) u)) (APF.RMA.box (poly2 T j E₁ E₂ 0) u) := by
  have q := T.hLt2 j hj
  have G := T.eqvReflMat j hj.le
  have sg16 : StabFix E₂ (hiN η lam • T.G j E₂) := smMat7 (G.eqv.evalEqU h₂) _
  have zero : isHomMap E₁ E₂ 0 = E₁ := funext fun ω => by simp [isHomMap]
  have hLocEqAdd_4 : moveVar g (pairV E₁ X) = pairV (fun ω => E₁ ω + rkBd p n (X ω)) X := funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun mvPolynomialInl ω)
  have proj := distBound_70 (g := g) (Z := pairV E₁ X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (APF.RMA.box (poly2 T j E₁ E₂ 0) u)
  refine le_of_eq_of_le ?_ proj
  rw [poly2, zero, ← (dist3 i₁ (q.isCentered _ h₁) (q.eqv.evalEqU h₁) (sg16.mono smInj) (hu.mono smInj2)).2,
    boxMonoEq i₁ i₂ smInj (q.isCentered _ h₁) (q.eqv.evalEqU h₁) ((G.isCentered _ h₂).smul _) sg16 hu, isoWithEq, q.eqv g _ h₁, g₁, smMat11 X u g mvPolynomialInl]
/-- 逐步推得关于和的断言。 -/ theorem finrankBoundLoc (hj : j < n) (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : LocU fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : SubHom W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : StabFix (pairV X Z) u)
    (hs : LowAct L ν ϑ R τ D (pairV X Z) (fun i => (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) u)
    (hy : dist y (hiN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, LocU (pairV E₁ E₂) → dist (poly2 T j E₁ E₂ s) ((poly2 T j E₁ E₂ s).truncate a) ≤ τ)
    (evalEqMap : ∀ E₁ E₂, LocU (pairV E₁ E₂) → ∃ χ : L2F L.S, StepH χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ ϑ * (L.stepSub_2 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evalEq_14 (s : AlgebraicClosure (ZMod p)) χ) (poly2 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, eventProb (fun ω => rkBd p n (X ω) + c i * ε (Z ω) ≠ rkBd p n (mvPPoly2 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : MSS → ZMod q) (hX' : LocU X') : IndepDist (δ + κ + 4 * τ + D) (T.q j) X' (rkBd p n) (locA3 X (stabProj X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := isRatLeSqrt (ZMod (p ^ n)) (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := isRatLeSqrt (ZMod (p ^ n)) (h₂.1.evalEqZero i₂.2.1)
  have h₁₂ : LocU (pairV E₁ E₂) := indepIff.2 ⟨h₁, h₂, i₁.mono smInjSm smInj⟩
  have i₁₂ := (i₁.elimA i₂).1
  obtain ⟨g, inlA2, dualNumberModel_2⟩ := locE5 h₁₂ i₁₂ fun z => Equiv.addRight (rkBd p n z.1, ε z.2)
  have g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω) := congrArg (Prod.fst ∘ ·) inlA2
  have g₂ : moveVar g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) inlA2
  obtain ⟨χ, range, fin, dg, opTgt⟩ := evalEqMap E₁ E₂ h₁₂
  have exMatFull := hs (pairV E₁ E₂) (fun i => poly2 T j E₁ E₂ (c i)) (fun i => (poly2 T j E₁ E₂ (c i)).truncate a)
    (poly2 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(matrixCondPoly hj h₁₂ _).1, (matrixCondPoly hj h₁₂ _).2,
      (stepH2 a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (matrixCondPoly hj h₁₂ 0).1
    (matrixCondPoly hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ opTgt (c i)) (by simpa using opTgt 0) fun i => by
      set v := yo (mvPPoly2 X fun ω => f i (Z ω))
      have inner := distBd v y v (hiN η lam • T.G j fun ω => ε (Z ω))
      have dualNum2 := distBd ((poly2 T j E₁ E₂ (c i)).truncate a) (APF.RMA.box v y) (poly2 T j E₁ E₂ (c i))
        (APF.RMA.box v (hiN η lam • T.G j fun ω => ε (Z ω)))
      rw [dist_self] at inner
      rw [dist_comm (L2F.truncate _ _)] at dualNum2
      linarith [distBound_51 g (APF.RMA.box ((poly2 T j E₁ E₂ (c i)).truncate a) (APF.RMA.box v y))
        (APF.RMA.box (poly2 T j E₁ E₂ (c i)) (APF.RMA.box v (hiN η lam • T.G j fun ω => ε (Z ω)))), clip E₁ E₂ (c i) h₁₂,
        distLeAdd_30 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ dualNumberModel_2 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := eqvEqY hX (smMat11 X u)
  refine hiHX (T.hLt2 j hj).eqv eqv (E := E₁) (X := X) (indepIff.2 ⟨h₁, hX, i₁.mono smInjSm
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (distBound_181 hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) dualNumberModel_2) hu).trans exMatFull
end APF.ResGeo.InjNat
end
end

section -- P.M92700
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K}
/-- 清除分母后证明 20 ≤ s.lam 等条件。 -/ private theorem Arithmetic.AbsCast.lamBound_30 (c : ℕ)
    (hAddLeAr : 14 * c + 7 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.tiA (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.tiA (c + 1) ^ 2 := by
  filter_upwards [Arithmetic.AbsCast.cLeLam 20 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 64 (14 * c + 6) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hl hJ₁ hJA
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
/-- 以 100 * (m + 1) 为上界。 -/ theorem Arithmetic.AbsCast.split (c : ℕ)
    (hAddLeAr : 14 * c + 7 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : MSS → Γ) (Z : MSS → Δ) (x ptSm z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ mvPolyAux_1018 ξ : L2F L.S),
    UnivFilterH ν s.J⁻¹ → s.tiA c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → LocU E → Indep E Z →
    (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ s.tiA (c + 1)) → IsPolar x₀ → StabFix E x₀ →
    (∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) → StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalEq_14 c₀ χ) x₀ ≤ 3 →
    L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018 → StepH mvPolyAux_1018 R → L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ → StepH ξ (2 * R) →
    dist (L.evalEq_14 c₀ ξ) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [Arithmetic.AbsCast.lamBound_30 c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s ⟨hl, hJA, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x ptSm z x₀ c₀ χ mvPolyAux_1018 ξ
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

section -- P.M85897
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.AbsCast.srA]
open RMA
/-- 清除分母后证明 0 < s.tiA 16 等条件。 -/
theorem Arithmetic.AbsCast.lamPos_2 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 0 < s.tiA 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiA 16 := by
  filter_upwards [Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 4 21 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hl hJA
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.tiA; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiA 16 := by rw [Sc.tiA, inv_pow]; field_simp; ring
/-- 逐步推得半径的比较关系。 -/
theorem Arithmetic.AbsCast.arithmeticSubIff_11 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : MSS → Δ)
    (z : ι → W.M.F) (mvPolyAux_1018 : L2F L.S), UnivFilterH ν s.J⁻¹ → (∀ i, StabFix Z (z i) ∧ StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCond ν (s.tiA 16) z mvPolyAux_1018 → StepH mvPolyAux_1018 (s.lam ^ 5) →
    LowAct L ν (s.tiA 16) (s.lam ^ 5) (s.tiA 17) (20 * √(m + 1)) Z z (L.evalEq_14 0 mvPolyAux_1018) := by
  filter_upwards [Arithmetic.AbsCast.split 16 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.lamPos_2,
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs ⟨hValuePos_4, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z mvPolyAux_1018 hν hz h₀ r₀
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

section -- P.M97765
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ}
/-- 化简后得到 0 < s.tiA (c + 1) 等条件。 -/ private theorem Arithmetic.AbsCast.addPos2 (k : ℝ) (c : ℕ)
    (hT : k ≤ Arithmetic.AbsCast.srA.T) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 0 < s.tiA (c + 1) ∧ k * s.tiA (c + 1) ≤ s.tiA c ∧ s.tiA c ≤ 1 := by
  filter_upwards [Arithmetic.AbsCast.lamBd4 k 0 c hT, Arithmetic.AbsCast.antitoneBd] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.tiA] using anti (Nat.zero_le c)⟩
/-- 利用单调性证明对数的比较关系。 -/ private theorem Arithmetic.AbsCast.primesGtLam {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (hAddLeAr : b + 2 * c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) → EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => s.lam ^ b * f p.1 ≤ s.tiA c ^ 2 := by
  filter_upwards [Arithmetic.AbsCast.powBd30 h₀,
    Arithmetic.AbsCast.lamBd 1 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 (b + 2 * c) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s instProperSpaceMat hc hb hJA hl f h0 sum
  clear hAddLeAr
  rw [one_mul] at hc hb
  have hJ0Aux : 0 < s.J := by linarith
  have tiA : s.tiA c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (EvalGtNcard.ofFinSm f h0 (inv_pos.2 hJ0Aux) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.tiA c * s.J⁻¹ * ResGeo.instProperSpaceMat C₀ s.J := by rw [tiA]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.tiA c ^ 2 := by rw [tiA]; field
variable (hA : NumMap d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
/-- 选取 w 使 IsRat d w (s.t ^ 2) (s.lam ^ 1)。 -/ private theorem Arithmetic.AbsCast.powLeIsRat (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ x : PathP MAI, x.FSF → radius (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.distBd23 (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.addPos2 2 c (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.evalEqDep 121 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalE9 (2 * C) 1 (Arithmetic.AbsCast.mulLeSr2 C) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear hAddLeAr
  have hn : radius (A.F x) ≤ s.t := (pow_le_pow_iff_left₀ (valNN _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have signE : 10 * √s.t * radius (A.F x) ≤ a := by
    have root : 11 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √s.t * √s.t = s.t := Real.mul_self_sqrt (by linarith)
    calc 10 * √s.t * radius (A.F x) ≤ 10 * √s.t * s.t := by gcongr
      _ ≤ (s.t - 1) * s.t := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (lawReal hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) signE
  obtain ⟨fin, height⟩ := hA.filterLoc x _ 0 δ₀ a hx
  have opTgt : dist (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ≤ s.tiA c := by
    have evalBd := (L2F.lipschitzGtLam a).dist_le_mul (A.F x) ((A.F x).discretize _ 0 δ₀)
    have round := L2F.distLeMul (θ := 0) δ₀ (A.F x)
    rw [subEqOne A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at evalBd
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ((A.F x).truncate a)]
  obtain ⟨isMaxIffAlgMap, mean⟩ := distBd2 (subEqOne A) (((A.F x).discretize _ 0 δ₀).truncate a) (A.toGsGeo.normE hx).1
  refine ⟨_, (IsRat.isMaxIffAlgMap hA fin (stepH2 a _)).mono (by linarith) (height.trans ?_), isMaxIffAlgMap.trans opTgt⟩
  have := mul_le_mul_of_nonneg_left (show radius (A.F x) + s.tiA (c + 1) ≤ 2 * s.t by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
/-- 选取 C' 使 C' = 1。 -/ theorem Arithmetic.AbsCast.isRatBd2 (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {Γ : Type} (Z : MSS → Γ), Loc Z → H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (entF A.toGsGeo Z) ≤ s.tiA c) :=
  ⟨1, rfl, (Arithmetic.AbsCast.powLeIsRat hA c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))).mono fun _ h _ _ hZImpl hH => h _ (setoidKer hZImpl) ((radiusentropy hZImpl).trans_le hH)⟩
/-- 选取 C' 使 C' = 1。 -/ theorem Arithmetic.AbsCast.subIffLeIsRat (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ I : Finset MAI, H (smSz I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (negFil A.toGsGeo I) ≤ s.tiA c) :=
  ⟨1, rfl, (Arithmetic.AbsCast.powLeIsRat hA c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))).mono fun _ h I hH => h _ (smH I) ((powEqSz I).2.trans_le hH)⟩
include h₀
/-- 构造满足距离条件的 y'、z'。 -/ private theorem Arithmetic.AbsCast.distBd84 (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 4 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.tiA (c + 1) ∧ dist z' z ≤ 2 * s.tiA (c + 1) ∧ A.IsFinGenerated (APF.RMA.box y' z') ∧
      StepH (APF.RMA.box y' z') (R + R' + 4 * s.tiA (c + 1)) ∧ d.D (APF.RMA.box y' z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      EvalGtNcard (s.tiA (c + 1)) fun p : sm12 C₀ s.J =>
        dist (A.reduceFil p.1 (APF.RMA.box y' z')) (APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z')) ≤ s.tiA (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFil p.1 y') (A.reduceFil p.1 z') + s.tiA (c + 1) := by
  filter_upwards [Arithmetic.AbsCast.primesGtLam h₀ (c + 1) (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.addPos2 2 c (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cLeLam 16 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam (8 * C) (Arithmetic.AbsCast.mulLeSr C),
    Arithmetic.AbsCast.lamBd 1 (3 * c + 2) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 3 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s algMapGt ⟨δ₀, δ₁, δ₂⟩ hl hC hLamEqDivEqMulInv hJA y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeAr
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    distBd31 (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have powLeAdd : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.tiA (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.tiA, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact hJA.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith, (algMapGt f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.tiA (c + 1) ^ 2 := le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFil p.1 y') (y := A.reduceFil p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
/-- 选取 C' 使 C' = 3 * c + 2。 -/ theorem Arithmetic.AbsCast.isRatBd (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 4 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (APF.RMA.box y z) ≤ s.tiA c ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 z)) ≤ s.tiA c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.distBd84 hA h₀ c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.addPos2 9 c (Arithmetic.AbsCast.xLeSr (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeAr
  obtain ⟨y', z', ny, nz, fin, range, height, algMapGt⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have opTgt := distBd y' z' y z
  obtain ⟨isMaxIffAlgMap, mean⟩ := distBd2 (subEqOne A) (APF.RMA.box y' z') (x := (APF.RMA.box y z))
    (by rw [L2F.addE, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.isMaxIffAlgMap hA fin range).mono (by linarith) height, by linarith, algMapGt.mono (by linarith) fun p hp => ?_⟩
  have shift := distBd3 p.1 (APF.RMA.box y' z').negShift (APF.RMA.box y' z')
  rw [L2F.negShift, L2F.dist14 (subEqOne A), abs_neg, ← L2F.negShift] at shift
  linarith [hp.1, distBd3 p.1 y' y, distBd3 p.1 z' z, distBd (A.reduceFil p.1 y') (A.reduceFil p.1 z') (A.reduceFil p.1 y) (A.reduceFil p.1 z),
    dist_triangle4 (A.reduceFil p.1 (APF.RMA.box y' z').negShift) (A.reduceFil p.1 (APF.RMA.box y' z')) (APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z'))
      (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 z))]
/-- 选取 C' 使 C' = 6 * c + 5。 -/ private theorem Arithmetic.AbsCast.bLeIsRat4 (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 6 * c + 7 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (APF.ResGeo.succBoxMem u N) ≤ N * s.tiA (2 * c + 1) ∧
      EvalGtNcard (N * s.tiA (2 * c + 1)) fun p : sm12 C₀ s.J =>
        dist (A.reduceFil p.1 w) (APF.ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) ≤ N * s.tiA (2 * c + 1)) := by
  obtain ⟨C', hAr2, box⟩ := Arithmetic.AbsCast.isRatBd hA h₀ (2 * c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box, Arithmetic.AbsCast.cLeLam 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 3 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 C' (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s box hl hc hC hJA u N R B hu hN hR hB
  clear hAddLeAr hAr2
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  -- 对 N 作归纳，分别处理初始情形与归纳步骤。
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.aevalIff hA, by simp [APF.ResGeo.succBoxMem], .filterH (by simp) fun p => ?_⟩
    simpa [APF.ResGeo.succBoxMem] using iffEqZeroDist.1 ((resE2 (A := A) p.1 0).2.trans valEqZero8)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, opTgt, algMapGt⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', matrixEqQ, valuationIff_2, hValIffBox⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [APF.ResGeo.succBoxMem, Nat.cast_succ]
    refine ⟨w', matrixEqQ.mono (by linarith) (by linarith), ?_, (algMapGt.depGt hValIffBox).mono (by linarith) fun p hp => ?_⟩
    · have := distBd w (u N) (APF.ResGeo.succBoxMem u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (APF.RMA.box w (u N)) (APF.RMA.box (APF.ResGeo.succBoxMem u N) (u N))]
    · have := distBd (A.reduceFil p.1 w) (A.reduceFil p.1 (u N)) (APF.ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) (A.reduceFil p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.reduceFil p.1 w') (APF.RMA.box (A.reduceFil p.1 w) (A.reduceFil p.1 (u N)))
        (APF.RMA.box (APF.ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) (A.reduceFil p.1 (u N)))]
/-- 选取 C' 使 C' = 6 * c + 5。 -/ theorem Arithmetic.AbsCast.bLeIsRat3 (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 6 * c + 7 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (spanList u N) ≤ s.tiA c ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (spanList (fun i => A.reduceFil p.1 (u i)) N) ≤ s.tiA c) := by
  obtain ⟨C', hAr2, sumsA⟩ := Arithmetic.AbsCast.bLeIsRat4 hA h₀ c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [sumsA, Arithmetic.AbsCast.lamBd4 1 c c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd] with s sumsA small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear hAddLeAr hAr2
  obtain ⟨w, rat, opTgt, algMapGt⟩ := sumsA u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.tiA (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.tiA c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹, (RMA.distE _ _ _).trans_le (mean _ opTgt), algMapGt.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [AGG.resE]
    exact (RMA.distE _ _ _).trans_le (mean _ hp)
/-- 用线性估计证明距离的比较关系。 -/ theorem Arithmetic.AbsCast.bLeDist (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 4 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 → EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist y z ≤ dist (A.reduceFil p.1 y) (A.reduceFil p.1 z) + s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.distBd84 hA h₀ c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.addPos2 9 c (Arithmetic.AbsCast.xLeSr (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear hAddLeAr
  obtain ⟨y', z', ny, nz, -, -, -, algMapGt⟩ := pair y z R R B B hy hz hR hR hB hB
  refine algMapGt.mono (by linarith) fun p hp => ?_
  linarith [hp.2, distBd3 p.1 y' y, distBd3 p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.reduceFil p.1 y') (A.reduceFil p.1 z') (A.reduceFil p.1 y) (A.reduceFil p.1 z)]
/-- 以 s.tiA c 为上界。 -/ theorem Arithmetic.AbsCast.sumLeD (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 2 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k), (E.sumR : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.sumR) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ E' : BinFm.Data (A.res p.1).M k, E.ResH p.1 E' → ∀ x : ℤ × ℤ, E'.saMvP (x.1, x.2) →
      dist (A.reduceFil p.1 (E.rHBd (atTopElim x))) (E'.rHBd (x.1, x.2)) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.primesGtLam h₀ (c + 1) c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 4 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd C (3 * c) (Arithmetic.AbsCast.xLeSr2 C) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd]
    with s algMapGt hl hc hC hJA ⟨_, _, pos, _⟩ k E hR diffExp hD
  clear hAddLeAr
  obtain ⟨evalA2, hEvalSum, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have powLeAdd : C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ s.J ^ 4 :=
    calc C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ C * E.sumR ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ hJA four_ne_zero)
  refine (algMapGt evalA2 hEvalSum fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.sumR * (∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR))
        ≤ 2 * E.sumR * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.sumR * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ hJA (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hEvalSum _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end
end
end

section -- P.M99520
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.Lift
variable [Arithmetic.AbsCast.srA]
open RMA
section Data
variable {K : Type} [Field K] {M : FMS.{0} K}
variable {hc : Function.Injective fun i => ((toNNRealSubm i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, BinFm.IntStep (z v) ρ}
end Data
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinFm.IntStep (z v) ρ) (fin : ∀ v, A.IsFinGenerated (z v))
end Exact
/-- 逐步推得 7 ≤ p.1.1。 -/ theorem Arithmetic.AbsCast.smBd4 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [Arithmetic.AbsCast.cBd 7 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
/-- 利用单调性证明与半径有关的存在性结论。 -/ theorem Arithmetic.AbsCast.exArSubIff (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 8 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J → ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ radius w ≤ ∑ v, radius (y v) + 6 ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFil p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.sumLeD hA h₀ (c + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.smBd4 h₀,
    Arithmetic.AbsCast.cLeLam 18 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cLeLam (6 + 6 * C) (Arithmetic.AbsCast.addLeSr5 C),
    Arithmetic.AbsCast.cBd 3 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd]
    with s fib idealLeOne hl hContAt hJA ⟨_, _, _, anti⟩ y R D hy hR hD
  clear hAddLeAr
  have midFrame : 0 ≤ R := (valNN _).trans ((hy 0).range.filterLeB A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hAddEqBy_14 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one midFrame]
  choose z fin cellA ht opTgt mean using fun v => (hy v).inlBd hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, BinFm.IntStep (z v) ρ := fun v => suppMonomialIff.1 (cellA v)
  obtain ⟨range, hRangeInt, hRangeInt_2⟩ := stepEqFin int fin
  have dEqAdd := finEqMul int fin
  have hLamEqBy_6 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have hSumEqBy : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hEMem3 := finLeSum2 hA int fin (one_le_pow₀ (by linarith)) hLamEqBy_6
  set E := injGtMat z ρ int fin
  have spanUniv_33 : |(E.rHBd (atTopElim (6, 1))).mom1| ≤ 6 := by
    rw [hRangeInt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.isMaxIffAlgMap hA (AGG.imSubset E.toData fin (atTopElim (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hEMem3.trans (add_le_add hSumEqBy ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans (hRangeInt_2.trans ?_)
    have : ∀ v, radius (z v) ≤ radius (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, opTgt v, show radius (z v) = dist (z v) 0 from rfl, show radius (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sumNeZero : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.sumR) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [dEqAdd, show E.H = 3 from rfl]
      push_cast at hLamEqBy_6 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := hSumEqBy.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJA 3])
    refine (fib E (by rw [dEqAdd]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hSdiffSubset, e⟩ := finE p.1 (idealLeOne p) int fin
    have h₁ : dist (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1))).negShift) (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1)))) ≤ 6 :=
      (distBd3 _ _ _).trans ((dist7 (L := A.M.Sub Unit) A.mass _).trans_le spanUniv_33)
    have h₂ := (hp E' red (6, 1) hSdiffSubset).trans (anti (Nat.zero_le _))
    have h₃ := distBd19 p.1 (injGtCl (idealLeOne p)) (fun v => A.reduceFil p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.reduceFil p.1 (z v)) (yb v) ≤ 2 + dist (A.reduceFil p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFil p.1 (y v)) _).trans (by linarith [distBd3 p.1 (z v) (y v), opTgt v])
    rw [e, Sc.tiA, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end
end
end

section -- P.M85803
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.Lift
variable [Arithmetic.AbsCast.srA]
open RMA
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense]
end Shadow
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
/-- 利用单调性证明与半径有关的存在性结论。 -/ theorem Arithmetic.AbsCast.exSubIffIsRat (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 6 * c + 27 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset MAI) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J → H (smSz I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧ radius w ≤ ∑ v, radius (y v) + 2 * s.lam * √(H (smSz I)) + 8 ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) (APF.RMA.box (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v : ℤ)) yb 6)
          (θ • negFil (A.res p.1) I)) ≤ ∑ v, dist (A.reduceFil p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, hAr2, powEqDet⟩ := Arithmetic.AbsCast.exArSubIff hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, neg⟩ := Arithmetic.AbsCast.subIffLeIsRat hA (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₃, hArMvP, box⟩ := Arithmetic.AbsCast.isRatBd hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [powEqDet, neg, box, Arithmetic.AbsCast.cLeLam 18 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 2 m (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.lamBd4 2 1 (c + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd4 2 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd] with s powEqDet neg box hl tendstoGtCoeff hm hJA hMulLeNonnegRight4 hMulLeNonnegRight3 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear hAddLeAr hAr2 hArBd hArMvP
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : ∀ a, s.tiA a ≤ 1 := fun a => by simpa [Sc.tiA] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have ideal4 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hJA hJA (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRat_2, hRat⟩ := powEqDet y R D hy (hR.trans (rkEqSm (by omega))) hD
  obtain ⟨n₀, hNeg, distLeMul2⟩ := neg I hI
  have hIsRatEqBy : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (hNeg.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have hDistEqBy_7 : dist (θ • n₀) (θ • negFil A.toGsGeo I) ≤ 1 := by
    rw [RMA.distE]
    rw [pow_one] at hMulLeNonnegRight4
    exact le_trans (by gcongr) (hMulLeNonnegRight4.trans (hOneBd28 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m := ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := box h (θ • n₀) _ _ _ _ rat hIsRatEqBy
    (by linarith [step c, rkEqSm (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, rkEqSm (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, sm67.mono (by linarith) (by linarith [step m]), ?_, (hRat.depGt hBoxRat).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have negOneSmulValuationEq : radius (negFil A.toGsGeo I) = √(H (smSz I)) := by
      rw [← (powEqSz (W := A.toGsGeo) I).2, Real.sqrt_sq (valNN _)]
    have hMulLeNonnegLeft8 : radius (θ • negFil A.toGsGeo I) ≤ 2 * s.lam * √(H (smSz I)) := by
      rw [val3, negOneSmulValuationEq]
      gcongr
    have := distBd h (θ • n₀) 0 0
    rw [boxEqTop] at this
    unfold radius at hRat_2 hMulLeNonnegLeft8 ⊢
    linarith [dist_triangle w (APF.RMA.box h (θ • n₀)) 0, dist_triangle (θ • n₀) (θ • negFil A.toGsGeo I) 0, hOneBd28 (c + 3)]
  · rw [pow_zero, mul_one] at hMulLeNonnegRight3
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (distBd3 p.1 _ _).trans hDistEqBy_7
    rw [AGG.resE p.1 θ (negFil _ I), res14] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((distBd _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [hOneBd28 (c + 3)]
end
end
end

section -- P.M70011
open Filter
open scoped NNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MatIsSymmCases
variable [Arithmetic.AbsCast.srA]
open RMA ExpectConst
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
/-- 选取 C₁ 使 C₁ = c + 52。 -/ theorem Arithmetic.AbsCast.dLeArith (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : c + 2 ≤ Arithmetic.AbsCast.srA.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J → ∃ r z₀, GaloisConjugateShifts d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', hAr2, box⟩ := Arithmetic.AbsCast.isRatBd hA h₀ 16 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box, Arithmetic.AbsCast.evalEqDep 5 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 2 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 2 (c + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd]
    with s box ht hl boxAnti hJA hJ₁ anti y G R D hy hG hR hD
  clear hAddLeAr hAr2
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := arithmeticLeLam (zero_le_one.trans l₁) (by linarith)
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have smMvP : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (hiN s.srMem s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have expE : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (hiN s.srMem s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, opTgt, red⟩ := box y _ R _ D _ hy (hG.smul hA (hiN s.srMem s.lam)) (hR.trans (rkEqSm (by norm_num)))
    (range.trans (expE.trans (rkEqSm (by norm_num)))) (hD.trans smMvP) (height.trans (hJA.trans smMvP))
  have pos : 0 < s.tiA 16 := anti.2.2.1 16
  have one : s.tiA 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.rNonneg hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.tiA 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.tiA 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.tiA 16 ≤ R + 3 * s.lam * s.t + s.tiA 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, cellA, ht', totalDegreeEqElim, mean⟩ := hw.inlBd hA pos (R' := r * s.tiA 16) (by nlinarith)
  rw [← lamEq_5 (zero_le_one.trans l₁)] at low cellA
  refine ⟨r, z₀, low, (lamEq_5 (zero_le_one.trans l₁) 16).symm ▸ high, fin, cellA, ht'.trans ?_, mean, ?_, red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [rkEqSm (show c + 1 ≤ c + C' + 1 by omega), rkEqSm (show C' ≤ c + C' + 1 by omega), pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (APF.RMA.box y (hiN s.srMem s.lam • G))]
  · rw [AGG.resE] at hp
    linarith [dist_triangle (A.reduceFil p.1 z₀) (A.reduceFil p.1 w) (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)), distBd3 p.1 z₀ w]
/-- 利用单调性证明距离的比较关系。 -/ theorem Arithmetic.AbsCast.injectiveBound (hA : NumMap d C) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.boxSubmodZMod C₀ + 1) → MixRen) (σ : Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)), A.IsFinGenerated z₀ →
    StepStep z₀ (s.polyMvP 16) (r * s.polyMvP 16) → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 → Function.Injective (boxMod2 ℚ ∘ σ) →
    A.IsFinGenerated (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    EvalGtNcard (s.tiA 21) fun p : sm12 C₀ s.J => Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) → ∀ x : ℕ, (∀ v, (x : AlgClosZMod p.1) ≠ boxMod2 _ (σ v)) →
      dist (A.reduceFil p.1 (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ x))
        (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => g i • A.reduceFil p.1 z₀) σ x) ≤ s.tiA 21 := by
  filter_upwards [Arithmetic.AbsCast.sumLeD hA h₀ 21 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), Arithmetic.AbsCast.mulLeLam_4 h₀,
    Arithmetic.AbsCast.cLeLam 2 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cLeLam (4 * C) (Arithmetic.AbsCast.mulLeSubring_5 C),
    Arithmetic.AbsCast.lamBd 1 16 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.antitoneBd]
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

section -- P.M07549
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
/-- 逐步推得 winMass η ≤ η。 -/ theorem expBd2 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : winMass η ≤ η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ pos]
  nlinarith
/-- 逐步推得 winMass s.srMem ≤ 1 / 100 等条件。 -/ theorem lamBound_16 : ∀ᶠ s : Sc in subIff2, winMass s.srMem ≤ 1 / 100 ∧ (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [evalEqDep 10, cLeLam 0] with s ht hl
  have h₀ : 0 ≤ s.srMem := sq_nonneg _
  have h₁ : s.srMem ≤ 1 / 100 :=
    calc s.srMem ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(expBd2 h₀ (by linarith)).trans h₁, ?_⟩
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  nlinarith
/-- 逐步推得 J ^ 2 ≤ (p.1 : ℕ)。 -/ theorem powBoundAux_123 {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (hJA : 1 ≤ J) (p : sm12 C₀ J) : J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ hJA (by omega)).trans p.2.1
open Classical in
/-- 以 (m + 1) / p + 1 为上界。 -/ theorem univLeAdd_3 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => boxMod2 K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p) (fun i _ => ?_) fun i hi j hj e => ?_
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2)))
  · have mod : (i : ℕ) + 1 ≡ j + 1 [MOD p] := (CharP.natCast_eq_natCast K p).1 ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    have : (i : ℕ) + 1 = j + 1 := by
      rw [← Nat.div_add_mod (i + 1) p, ← Nat.div_add_mod (j + 1) p, mod, show (i + 1) / p = (j + 1) / p from e]
    exact Fin.ext (by omega)
/-- 清除分母后证明模整数环的等式。 -/ theorem subIffAlgClosure {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J,
    UnivFilterH (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.boxSubmodZMod C₀)) s.J⁻¹ := by
  filter_upwards [cBd 2] with s hJA p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.boxSubmodZMod C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) + (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast univLeAdd_3 _ _ _ c) card
/-- 给出 100 * Real.log (s.logLeRk2 n C₀ k') 的上界。 -/ theorem logBound_57 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k' ≤ k,
    100 * Real.log (s.logLeRk2 n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [mulLePow2 n (C₀ := C₀) (by omega), evalEqDep (100 * (k * ((n + 4) * C₀ + 21) + 2)), evalEqDep 1, cBd 1]
    with s ⟨_, hD, _⟩ ht h1 hJA k' hk
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have oneLeLog_6 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.logLeRk2 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * s.t :=
    calc Real.log (s.logLeRk2 n C₀ k') ≤ Real.log (3 * (s.algMap n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.logLeRk2]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.logSubIff n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.logSubIff]
      _ ≤ 2 * s.t + k * (((n + 4) * C₀ + 21) * s.t) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * s.t := by linarith
    _ ≤ s.t * s.t := by gcongr
    _ ≤ s.t ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
/-- 利用单调性证明 Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J。 -/
theorem logBound_50 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [evalE9 (n * (C₀ + 1)) 1, lamBd2] with s hl ⟨ht, _, hJA⟩ p
  have hEqAux_41 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * s.t) := by gcongr
    _ ≤ s.J := by linarith
/-- 以 s.J⁻¹ ^ 4 为上界。 -/ theorem addLePow_8 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k,
    ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [mulLePow2 n (C₀ := C₀) (by omega), cBd 1] with s ⟨_, _, hb⟩ hJA k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJA
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.boxSubmodZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have facBd : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.algMap n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.logLeRk2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.algMap n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.algMap n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.algMap n C₀ : ℝ) ^ k * s.algMap n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
set_option maxRecDepth 4096 in
/-- 清除分母后证明 (s.polyMvP 16 : ℝ) = s.tiA 16 等条件。 -/
theorem powLeMul_2 : ∀ᶠ s : Sc in subIff2, (s.polyMvP 16 : ℝ) = s.tiA 16 ∧ s.tiA 16 * s.lam ^ 4 ≤ 1 ∧ s.tiA 16 ≤ 1 ∧ s.tiA 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.tiA 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.tiA 16 ≤ 1 / 2 := by
  filter_upwards [cLeLam 1, lamBd 80 60, lamBd4 324 4 11, lamBd4 2 0 16] with s hl hJA h₁ h₂
  have pos : 0 < s.lam := by linarith
  have hLtOfLtOfLeEq_17 : 0 < s.J := lt_of_lt_of_le (by positivity) hJA
  have hUnfoldEq_5 : ∀ c, 0 < s.tiA c := fun c => by unfold Sc.tiA; positivity
  have ti₁ : ∀ c, s.tiA c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.tiA 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (hUnfoldEq_5 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.tiA, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (hUnfoldEq_5 16).le]
/-- 给出 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) 的上界。 -/ theorem lamBound_23 (a : ℕ) : ∀ᶠ s : Sc in subIff2, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.erA a * s.lam := by
  filter_upwards [evalE9 (43 ^ 2) (2 * (a + 1)), lamBd2] with s h ⟨ht, hl, _⟩
  have root : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ s.t * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : (s.t * √s.lam) ^ 2 = s.t ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * (s.t * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Sc.erA, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ s.t ^ a * (43 * (s.t * √s.lam)) := by gcongr; linarith
    _ = 43 * s.t ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end APF.ResGeo.InjNat
end
end

section -- P.M23917
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.AbsCast.srA]
open RMA
/-- 逐步推得 winMass s.srMem ≤ 1 / 100 等条件。 -/
theorem Arithmetic.AbsCast.lamBound_16 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, winMass s.srMem ≤ 1 / 100 ∧ (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [Arithmetic.AbsCast.evalEqDep 10 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ht hl
  have h₀ : 0 ≤ s.srMem := sq_nonneg _
  have h₁ : s.srMem ≤ 1 / 100 :=
    calc s.srMem ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(expBd2 h₀ (by linarith)).trans h₁, ?_⟩
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  nlinarith
/-- 清除分母后证明模整数环的等式。 -/ theorem Arithmetic.AbsCast.subIffAlgClosure {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J,
    UnivFilterH (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.boxSubmodZMod C₀)) s.J⁻¹ := by
  filter_upwards [Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.boxSubmodZMod C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) + (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast univLeAdd_3 _ _ _ c) card
/-- 给出 100 * Real.log (s.logLeRk2 n C₀ k') 的上界。 -/ theorem Arithmetic.AbsCast.logBound_57 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k' ≤ k,
    100 * Real.log (s.logLeRk2 n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.evalEqDep (100 * (k * ((n + 4) * C₀ + 21) + 2)) (Arithmetic.AbsCast.addLeSubring_11 n C₀ hm),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 hJA k' hk
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have oneLeLog_6 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.logLeRk2 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * s.t :=
    calc Real.log (s.logLeRk2 n C₀ k') ≤ Real.log (3 * (s.algMap n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.logLeRk2]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.logSubIff n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.logSubIff]
      _ ≤ 2 * s.t + k * (((n + 4) * C₀ + 21) * s.t) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * s.t := by linarith
    _ ≤ s.t * s.t := by gcongr
    _ ≤ s.t ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
/-- 利用单调性证明 Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J。 -/ theorem Arithmetic.AbsCast.logBound_50 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [Arithmetic.AbsCast.evalE9 (n * (C₀ + 1)) 1 (Arithmetic.AbsCast.addLeSr2 n C₀) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s hl ⟨ht, _, hJA⟩ p
  have hEqAux_41 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * s.t) := by gcongr
    _ ≤ s.J := by linarith
/-- 以 s.J⁻¹ ^ 4 为上界。 -/ theorem Arithmetic.AbsCast.addLePow_8 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k,
    ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega), Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ⟨_, _, hb⟩ hJA k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJA
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.boxSubmodZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have facBd : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.algMap n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.logLeRk2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.algMap n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.algMap n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.algMap n C₀ : ℝ) ^ k * s.algMap n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
/-- 逐步推得 (s.polyMvP 16 : ℝ) = s.tiA 16 等条件。 -/
theorem Arithmetic.AbsCast.powLeMul_2 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, (s.polyMvP 16 : ℝ) = s.tiA 16 ∧ s.tiA 16 * s.lam ^ 4 ≤ 1 ∧ s.tiA 16 ≤ 1 ∧ s.tiA 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.tiA 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.tiA 16 ≤ 1 / 2 := by
  filter_upwards [Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 80 60 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd4 324 4 11 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd4 2 0 16 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hl hJA h₁ h₂
  have pos : 0 < s.lam := by linarith
  have hLtOfLtOfLeEq_17 : 0 < s.J := lt_of_lt_of_le (by positivity) hJA
  have hUnfold5 : ∀ c, 0 < s.tiA c := fun c => by unfold Sc.tiA; positivity
  have ti₁ : ∀ c, s.tiA c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.tiA 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (hUnfold5 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.tiA, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    rw [← div_eq_mul_inv, div_le_one hLtOfLtOfLeEq_17]
    calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.cast_nonneg steps _) (by norm_num)
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ _ := hJA
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (hUnfold5 16).le]
/-- 给出 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) 的上界。 -/ theorem Arithmetic.AbsCast.lamBound_23 (a : ℕ)
    (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.erA a * s.lam := by
  filter_upwards [Arithmetic.AbsCast.evalE9 (43 ^ 2) (2 * (a + 1)) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s h ⟨ht, hl, _⟩
  clear hAddLeArith_2
  have root : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ s.t * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : (s.t * √s.lam) ^ 2 = s.t ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * (s.t * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Sc.erA, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ s.t ^ a * (43 * (s.t * √s.lam)) := by gcongr; linarith
    _ = 43 * s.t ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end
end
end

section -- P.M94734
open scoped NNReal
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X] {𝒦 : Set X}
/-- 求出 radius (proj 𝒦 z) ^ 2 的等价表达式。 -/ theorem projEqDist (h : BoxSum 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radius (proj 𝒦 z) ^ 2 = radius z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [intIoi, (projE h hc z).2.1]
  ring
/-- 改写后证明 radius (proj 𝒦 z) ≤ radius z。 -/ theorem projBd (h : BoxSum 𝒦) (hc : IsClosed 𝒦) (z : X) : radius (proj 𝒦 z) ≤ radius z :=
  (sq_le_sq₀ (valNN _) (valNN _)).1 (by rw [projEqDist h hc]; exact sub_le_self _ (sq_nonneg _))
omit [CAT0 X] in
/-- 证明 radius x ≤ radius y + dist x y。 -/ theorem distBd15 (x y : X) : radius x ≤ radius y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)
/-- 给出 radius (APF.RMA.box x y) 的上界。 -/ theorem spanLeCard (x y : X) : radius (APF.RMA.box x y) ≤ radius x + radius y := by
  simpa [radius] using distBd x y 0 0
/-- 以 radius (proj 𝒦 u) ^ 2 为上界。 -/ theorem powLeProj (h : BoxSum 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (hLamBd3 : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * radius g ^ 2 - κ * radius g ≤ cPair u g) : ϱ ^ 2 * radius g ^ 2 - 2 * κ * ϱ * radius g ≤ radius (proj 𝒦 u) ^ 2 := by
  have up : cPair u g ≤ radius (proj 𝒦 u) * radius g := ((projE h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (matLeMul _ _))
  rcases (valNN g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * radius g - κ ≤ radius (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * radius g := by positivity
  rcases le_total (ϱ * radius g) κ with hle | hle
  · nlinarith [sq_nonneg (radius (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone
variable {K : Type} [Field K] {W : GsGeo K} {Γ : Type}
/-- 证明 totalRank (W.M.Sub Unit) = 1。 -/ theorem matE7 (W : GsGeo K) : totalRank (W.M.Sub Unit) = 1 := W.mass
/-- 改写后证明 dist x.negShift x = |x.mom1|。 -/ theorem dist7 (x : W.M.F) : dist x.negShift x = |x.mom1| := by
  rw [L2F.negShift, L2F.dist14 (matE7 W), abs_neg]
/-- 给出 dist (stabProj Z x) (stabProj Z y) 的上界。 -/ theorem distBound_34 (Z : MSS → Γ) (x y : W.M.F) : dist (stabProj Z x) (stabProj Z y) ≤ dist x y := by
  simpa [stabProj] using (lipschitzProj ((smMatCl Z).1.projSmul (smMatCl Z).2)).dist_le_mul x y
/-- 证明 StabFix Z (stabProj Z x)。 -/ theorem smMat11 (Z : MSS → Γ) (x : W.M.F) : StabFix Z (stabProj Z x) := (projE (smMatCl Z).1 (smMatCl Z).2 x).1
/-- 改写后证明 (stabProj Z x).mom1 = 0。 -/ theorem valueEqZero_100 (Z : MSS → Γ) {x : W.M.F} (hx : x.mom1 = 0) : (stabProj Z x).mom1 = 0 := by
  have fix : StabFix Z (stabProj Z x).negShift := fun g hg => by
    rw [L2F.negShift, W.arLeftMat, W.natAbs3, ← W.arLeftMat, smMat11 Z x g hg]
  have opTgt : dist x (stabProj Z x).negShift ≤ dist x (stabProj Z x) := by
    rw [dist_comm, dist_comm x]
    exact (distBd2 (matE7 W) _ hx).1
  have e : (stabProj Z x).negShift = stabProj Z x := pEqProj ((smMatCl Z).1.projSmul (smMatCl Z).2) fix opTgt
  rw [← e, L2F.valEqZero13 (matE7 W)]
/-- 逐步推得 radius (polyIff u) ≤ |u.mom1|。 -/ theorem distBd16 {A : AGG} (u : A.M.F) : radius (polyIff u) ≤ |u.mom1| := by
  obtain ⟨inv, self, -⟩ := projE (X := A.M.F) clAux2.1 clAux2.2 u
  change cPair u (polyIff u) = radius (polyIff u) ^ 2 at self
  have isMaxIffAlgMap : cPair u.negShift (polyIff u) ≤ 0 := matH2 (L2F.valEqZero13 (matE7 _) u) _ inv
  rw [L2F.negShift, L2F.mat33, self] at isMaxIffAlgMap
  have mean : u.mom1 * (polyIff u).mom1 ≤ |u.mom1| * radius (polyIff u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (L2F.sqEqNonnegLe (matE7 _) _) (abs_nonneg _)
  rcases (valNN (polyIff u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos
end APF.ResGeo.MatIsSymmCases
end
end

section -- P.M22662
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
omit [Fact p.Prime] [NeZero p] in
/-- 构造满足基数条件的 c。 -/ theorem addLeCard_6 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hNeA : α ≠ γ) (a : σ × Fin n → ℝ≥0)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResGeo.ExpSr W n η Λ) (l : ℝ),
      𝒥.SmMod2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
      Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) α γ a k
        (η * (n * ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) + c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := by
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  refine ⟨2 * n * k * (2 + 2 * n + n * ∑ q, a q), fun p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs => ?_⟩
  have dep : ∀ (l : Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m + 1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep, CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]
end APF.Ultralimits
end
end

section -- P.M28858
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W}
namespace PrSys
variable (S : PrSys D)
variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : MSS → ZMod (p ^ n)}
variable [W.IsDense]
/-- 以 fun i => if i < j then γ else 0 定义此量。 -/ private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
end PrSys
end APF.PPM
end
end
