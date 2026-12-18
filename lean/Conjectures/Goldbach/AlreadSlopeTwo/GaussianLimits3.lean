import Conjectures.Goldbach.AlreadSlopeTwo.SuccessiveDistances
import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits2
import Conjectures.Goldbach.AlreadSlopeTwo.NullSpaceCertificates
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

/-! 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 用素数的对数加权局部秩，比较它与截断滤过的阿拉凯洛夫次数。 通过整本原元作限制标量，以判别式控制坐标和特征多项式的大小。 -/

section -- P.M42804
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA IsBigAsymptotics
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 用归纳法证明S.SuccH的等式。 -/ theorem bothLamGt [DecidableEq σ] {Z : σ → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.lam3.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2.1).trans (valEqZero87 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (mat149 ha hb)).trans
      (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((isLittleOZeroMono (both.mono fun p hp => single23 hp.1 hp.2.1 q t)).trans
      (rootFilterPrimesGt (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (isLittleOZeroMono (both.mono fun p hp => (single23 hp.1 hp.2.2 q t).symm))
/-- 证明S.KillingSm的等式。 -/ private theorem polynomialEqEqRes [DecidableEq σ] {Z : σ → smVarieties} {E} (hE : R.FilterPrimesPrimes Z E) {x : S.X} {a}
    (h : S.KillingSm x fun p => S.ζ p (E p) a) (g : ProjVarsAux) : S.KillingSm (g • x) fun p => S.ζ p (fun α => moveVar (g p.1) (E p α)) a :=
  (h.valStrictBd g).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp => hp.1.zMod_5 _ a (g p.1) hp.2))
/-- 选取 x 使 S.D x ≤ (j + 1) * S.κ * R.logLeRk2 z。 -/
theorem singleGt_2 {Z : smVarieties} {z} (h : R.MesUnif Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.logLeRk2 z ∧
    ∀ E, R.FilterPrimesPrimes (fun _ : Unit => Z) E → S.KillingSm x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, opTgt⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := filterE2 adm hat.1 opTgt
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hL.1 h.1 (UFTopUnif.LocMeasureCond_2.monoNonneg hL h)
  refine ⟨g • x, (S.antisymmInvSmulSmulEq g x).trans_le ((S.csInfLeInlCondLe rep).trans height), fun E hE => ?_⟩
  exact (S.polynomialEqEqRes hat ⟨y, rep, opTgt⟩ g).congr (S.bothLamGt ((hat.smul hL.1 g).fEqIsBigO hg) hE _)
/-- 构造满足和式条件的 x。 -/ private theorem overEq [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {E} (hE : R.FilterPrimesPrimes Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.logLeRk2 (z q.1)) ∧ S.KillingSm x fun p => S.ζ p (E p) a := by
  have both := S.lam3.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, polynomialEqEqZero.congr (isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2).symm))⟩
    simpa using (S.natAbsEqMul2 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, submatAux⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨(APF.Ultralimits.MetricCone.box x y), (S.addBound_47 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (submatAux.box ry).congr (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, submatAux⟩ := S.singleGt_2 (h q.1) q.2
    refine ⟨t • x, ?_, ((submatAux _ (hE.comp (only q.1))).smul t).congr (isLittleOZeroMono (both.mono fun p hp => ?_))⟩
    · rw [S.natAbsEqMul2, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← single23 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]
omit [Fintype σ] in
/-- 证明 Loc (Z α i)。 -/ private theorem locAux_43 {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i
/-- 分情况证明S.KillingSm的等式。 -/
theorem overEqUnfoldGt [DecidableEq σ] {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) {E} (hE : R.FilterPrimesPrimes Z E) (a) :
    S.KillingSm (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.overEq (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hEImpl, red⟩ := good.2.choose_spec
    exact red.congr (S.bothLamGt (subsingletonElimAux_3 _ _ hEImpl) hE a)
  · exact absurd ⟨locAux_43 h, x, E, subsingletonElimAux_3 _ _ hE, hx⟩ good
/-- 证明 S.K Z a = 0。 -/ private theorem aEqZero_7 {Z : σ → smVarieties} (hi : ¬ R.MeasureUniformOnCond_2 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@UFTopUnif.FilterPrimesPrimes.primesIffFEq _ _ _ (_) _ _ hE l)
/-- 选取 c 使 c.comb = S.K Z。 -/ theorem combEq_2 [DecidableEq σ] (Z : σ → smVarieties) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) :
    ∃ c : CombAddEqMatrixCombData S.X (σ × Fin R.n) (cardEqT σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have both := S.lam3.and hE.1
  have red := S.overEqUnfoldGt h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2))).isomorphicA
      ((red a).box (red b))
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.smul _ t a hp.2))).isomorphicA ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendstoGtLim (red b)) (tendstoGtMatrix_12 hE.1 a b)
/-- 证明S.K的等式。 -/ theorem locLamGt (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.MesUnif (Z α) z)
    (hi : R.MeasureUniformOnCond_2 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) : S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  exact ((S.overEqUnfoldGt h hE a).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).isomorphicA (S.overEqUnfoldGt (fun β => h (e β)) (hE.comp e) _)
/-- 分情况证明 g • S.K Z a = S.K (fun α => g • Z α) a。 -/ theorem impSmulGt (Z : σ → smVarieties) (g : ProjVarsAux) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (g • Z α) z := fun α => (h α).imp fun z hz => UFTopUnif.LocMeasureCond_2.smul hz g
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.polynomialEqEqRes hE (S.overEqUnfoldGt h hE a) g).isomorphicA (S.overEqUnfoldGt h' (hE.smul (locAux_43 h) g) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 (locAux_43 h') (locAux_43 h) (UFTopUnif.zeroGtCongrGt (locAux_43 h) g))]
    have zero : S.filterAux_13 g 0 = 0 := by simpa only [RMA.zero_smul'] using S.filterEq_7 g 0 0
    exact Subtype.ext zero
/-- 分情况证明 S.K Z a = S.K Z' a。 -/ theorem impLocEq (Z Z' : σ → smVarieties) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.RealCond_2 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (Z' α) z := fun α => (h α).imp fun z hz =>
    UFTopUnif.LocMeasureCond_2.monoValueNonneg_2 hz (fun _ => l α) (UFTopUnif.monoValueNonneg_3 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.overEqUnfoldGt h hE a).isomorphicA (S.overEqUnfoldGt h' (hE.fEqIsBigO e) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 l (locAux_43 h) (UFTopUnif.monoValueNonneg_3 (locAux_43 h) l e).symm)]
/-- 分情况证明左端表达式等于 S.K Z a。 -/ theorem updateEq_2 [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) (a) (hNeA : α ≠ γ)
    (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) (hβ : R.FilterExp2 β) (bothAux_3 : R.FilterExp2 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z)
    (hl : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) : S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have h' : ∀ δ, ∃ z, R.MesUnif (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.overEqUnfoldGt h' (hE.mvPDvdEval hNeA hβ h0) a).congr (isLittleOZeroMono ?_)).isomorphicA (S.overEqUnfoldGt h hE a)
  filter_upwards [S.lam3, hE.1, IdxDiscrete.filterPrimesIsUnit hβ h0] with p hζ hu unit using hζ.mvPDvdEval _ a α γ _ _ hNeA unit hu hl
/-- 给出 S.D (S.K (fun _ : Unit => Z) fun p => a p.2) 的上界。 -/ theorem mulBoundAux_50 (Z : smVarieties) (z) (a : Fin R.n → ℝ≥0) (h : R.MesUnif Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n S.κ a * R.logLeRk2 z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow h.1 (UFTopUnif.LocMeasureCond_2.cardCompTendsto h)
  obtain ⟨x, hx, red⟩ := S.overEq (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.overEqUnfoldGt (fun _ => ⟨z, h⟩) hE _).isomorphicA red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, eNNRealLeMetric, Finset.sum_mul, mul_assoc]
end IndepH
end APF.Ultralimits
end
end

section -- P.M45997
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 用极限定义 valLePow3。 -/ abbrev valLePow3 : LimitGeometry R where
  X := S.X
  isoWithEq g x y := Subtype.ext (S.filterEq_18 g x.1 y.1)
  projectiveVarieties_8 g t x := Subtype.ext (S.filterEq_7 g t x.1)
  mat11 g x y := S.matrixEq_389 g x.1 y.1
  D := S.D
  valNonneg4 := S.valNonneg4
  natAbsEqMul2 := S.natAbsEqMul2
  antisymmInvSmulSmulEq := S.antisymmInvSmulSmulEq
  lowerSemicontinuousAux := S.lowerSemicontinuousAux
  bdd := S.isBddGtFm
  clip := S.inlLeDist
  hClipMemBdd a x := S.filterMemLam a x.1 x.2
  repLeastLe := S.repLeastLe
  shortLipschitzWithLe := S.shortLipschitzWithLe
  tendstoGtAtTop_11 := S.tendstoGtAtTop_11
  bdd_smul _ t _ h := lam5.smul h t
  κ := S.κ
  hValuePos_7 := S.hValuePos_7
  K := S.K
  combEq_2 := S.combEq_2
  locLamGt := S.locLamGt
  impSmulGt := S.impSmulGt
  impLocEq := S.impLocEq
  updateEq_2 := S.updateEq_2
  mulBoundAux_50 := S.mulBoundAux_50
  B 𝔭 := (S.surjIffVal 𝔭).B
  ν 𝔭 := (S.surjIffVal 𝔭).ν
  limTop 𝔭 := (S.surjIffVal 𝔭).limTop
  subgroupEquiv_5 _ g x h := (S.bGt h).subgroupEquiv_5 g x
  hDistBound _ x y h := (S.bGt h).hDistBound x y
  hDistEq_3 _ x h := (S.bGt h).hDistEq_3 x
  distZero _ x h := (S.bGt h).distZero x
  valueEqZero_54 _ x h := (S.bGt h).valueEqZero_54 x
  natAbsEqMul _ t x p h := (S.bGt h).natAbsEqMul t x p
  subgroupEquiv_6 _ g x p h := (S.bGt h).subgroupEquiv_6 g x p
  subLeDist_3 _ x y p q h := (S.bGt h).subLeDist_3 x y p q
  matrixBound_9 _ x z h := (S.bGt h).matrixBound_9 x z
  hDistBound_4 _ x p h := (S.bGt h).hDistBound_4 x p
  col := S.depthBound_5
  distLeE := S.distLeE
end IndepH
end APF.Ultralimits
end
end

section -- P.M31496
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 以 ℕ → S.A.M.Sub Unit 定义此量。 -/ abbrev sa3 : Type := ℕ → S.A.M.Sub Unit
/-- 证明与N有关的存在性结论。 -/ theorem subGt : ∃ (N : Type) (_ : CRL N), Nonempty (CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) N) :=
  CRL.subGt R.U _ 1 fun _ => S.A.mass.le
/-- 以 S.subGt.choose 定义此量。 -/ def SubGtCarrier : Type := S.subGt.choose
/-- 为类型推断提供 CRL 实例。 -/ instance : CRL S.SubGtCarrier := S.subGt.choose_spec.choose
/-- 以 S.subGt.choose_spec.choose_spec.some 定义此量。 -/
def hyperfilterNeMul : CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) S.SubGtCarrier := S.subGt.choose_spec.choose_spec.some
/-- 以 S.hyperfilterNeMul.cls 定义此量。 -/ abbrev idlInc : LatticeHom S.sa3 S.SubGtCarrier := S.hyperfilterNeMul.cls
/-- 求出 S.idlInc (T ⊔ T') 的等价表达式。 -/ theorem idealInc (T T' : S.sa3) : S.idlInc (T ⊔ T') = S.idlInc T ⊔ S.idlInc T' := S.idlInc.map_sup' _ _
/-- 求出 S.idlInc (T ⊓ T') 的等价表达式。 -/ theorem idealInc2 (T T' : S.sa3) : S.idlInc (T ⊓ T') = S.idlInc T ⊓ S.idlInc T' := S.idlInc.map_inf' _ _
/-- 以 (S.hyperfilterNeMul.surj T).choose 定义此量。 -/ def matAckMem (T : S.SubGtCarrier) : S.sa3 := (S.hyperfilterNeMul.surj T).choose
/-- 证明 S.idlInc (S.matAckMem T) = T。 -/ theorem idealInclusionEqT (T : S.SubGtCarrier) : S.idlInc (S.matAckMem T) = T := (S.hyperfilterNeMul.surj T).choose_spec
/-- 以 (S.lam i : ℝ≥0)⁻¹ • y i 定义此量。 -/ def hySumMem (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i
/-- 用mvPIffHyperfilter定义 supId。 -/ def supId (x : S.X) : L2F S.SubGtCarrier := S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem (S.rep x))
/-- 将 word、deg组织成一组数据。 -/ structure mat24 (T : S.sa3) : Prop where
  word : ∀ i, S.A.StepGen (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)
/-- 用秩定义 lamAbs。 -/ def lamAbs (T : S.sa3) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • L2F.ofLatEl (T i)).shift (-(⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ))
open Classical in
/-- 根据条件分段定义 isAlgIsRing。 -/ def isAlgIsRing (T : S.sa3) : S.X := if h : ∃ x : S.X, S.InlH (S.lamAbs T) x.1 then h.choose else 0
/-- 给出 rHEqSupp 的逐点定义。 -/ def rHEqSupp (T : S.sa3) : ℝ := ultralimit R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)
/-- 以 .inf (u₀ R) 定义此量。 -/ abbrev P₀ (R : UFTopUnif) : valSr := .inf (u₀ R)
/-- 用S.valLePow3.limTop定义 indepCond。 -/ def indepCond (x z : S.X) : ℝ := S.valLePow3.limTop (P₀ R) x (S.valLePow3.ν (P₀ R) z)
/-- 用和定义 matrixPowerSeries。 -/ def matrixPowerSeries (z : S.X) (T : S.sa3) : ℝ := S.rHEqSupp T + S.indepCond (S.isAlgIsRing T) z
/-- 要求 S.mat24 T 等条件。 -/ def valPrimes (z : S.X) (T : S.sa3) : Prop := S.mat24 T ∧ S.matrixPowerSeries z T = 0
/-- 给出 withZeroMultiplicative 的逐点定义。 -/ def withZeroMultiplicative (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)
/-- 用对数定义 logRel。 -/ def logRel (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * ((S.A.pl ℓ).T.rel (S.A.realize ℓ U) ((S.A.pl ℓ).T.subA (φ * m.factorization ℓ) (S.A.realize ℓ U'))).toReal
/-- 给出 lengthA 的逐点定义。 -/ def lengthA (u : ℕ → ℕ) (g : ℝ) (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)
/-- 用素数定义 arithmeticActionSubring。 -/ abbrev arithmeticActionSubring : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit
/-- 将 tm、opTgt组织成一组数据。 -/ structure SubalgebraMatrixTendstoLamData (T : S.sa3) (V : S.arithmeticActionSubring) : Prop where
  tm : S.mat24 T
  opTgt : Tendsto (fun p : ℕ × Nat.Primes => RLat.rkDist (S.A.red p.2 (T p.1)) (V p)) R.filterPrimes (𝓝 0)
end IndepH
/-- 规定a所需满足的全称条件。 -/ def StepCond_4 {L : Type*} [CRL L] (y y' : L2F L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a
end APF.Ultralimits
end
end

section -- P.M82282
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.L2F
open RMA
variable {L : Type*} [CRL L] {T K : L} {x : L2F L} {c : ℝ}
/-- 给出 (ofLatEl T).step a ⊓ (ofLatEl K).step b 的上界。 -/ private theorem stepBoundAux_41 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (ofLatEl T).step a ⊓ (ofLatEl K).step b ≤ (ofLatEl (T ⊔ K)).step a ⊓ (ofLatEl (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((ofLatEl T).anti h)).trans ?_)
  · simp only [stepEqBot2]
    split_ifs <;> simp
  · simp only [stepEqBot2]
    split_ifs <;> simp
/-- 求出 (APF.RMA.box (ofLatEl T) (ofLatEl K)) 的等价表达式。 -/
theorem iInfMonoEq (T K : L) : (APF.RMA.box (ofLatEl T) (ofLatEl K)) = (APF.RMA.box (ofLatEl (T ⊔ K)) (ofLatEl (T ⊓ K))) := by
  refine xEqY7 (fun c => ?_) ?_
  · rw [stepEqIcc, stepEqIcc]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (stepBoundAux_41 T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact stepBoundAux_41 K T h
  · simp only [addE, matIdEq, RLat.val_sup_add_val_inf, le_refl]
end APF.L2F
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 化简后得到 APF.totalRank S.SubGtCarrier = 1。 -/ theorem oneEq_61 : APF.totalRank S.SubGtCarrier = 1 :=
  tendsto_nhds_unique S.hyperfilterNeMul.tendstoGtLam4 (by simpa only [TransIsLtOne.matE7] using tendsto_const_nhds)
/-- 求出 dist (S.hySumMem y i) (S.hySumMem y' i) 的等价表达式。 -/ private theorem distEq_160 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.hySumMem y i) (S.hySumMem y' i) = dist (y i) (y' i) / S.lam i := by
  rw [hySumMem, hySumMem, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
/-- 求出 RMA.cPair (S.hySumMem y i) (S.hySumMem y' i) 的等价表达式。 -/ private theorem matrixEq_551 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    RMA.cPair (S.hySumMem y i) (S.hySumMem y' i) = RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [hySumMem, hySumMem, mat4, matE2, NNReal.coe_inv, NNReal.coe_natCast]
  ring
/-- 改写后证明 (S.hySumMem y i).mom1 = (y i).mom1 / S.lam i。 -/ private theorem lamEq_87 (y : ℕ → S.A.M.F) (i : ℕ) : (S.hySumMem y i).mom1 = (y i).mom1 / S.lam i := by
  rw [hySumMem, L2F.mul2, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
/-- 求出 (S.hySumMem y i).step a 的等价表达式。 -/ private theorem stepEq_64 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.hySumMem y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [hySumMem, L2F.stepBd ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
/-- 用线性估计证明 L2F.FilterDist R.U (S.hySumMem y)。 -/
private theorem lowIntFilterUpwards {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * S.lam i⌉₊) : L2F.FilterDist R.U (S.hySumMem y) := by
  refine .lowInt (a + 1) ?_
  filter_upwards [h, S.lamBound_3] with i hi h₁
  refine ((hi.exComputableCase.smul _).mono ?_).lamE2
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith
/-- 化简后得到 L2F.FilterDist R.U (S.hySumMem y)。 -/ private theorem InlH.lamGt (h : S.InlH y x.1) : L2F.FilterDist R.U (S.hySumMem y) := by
  refine .rootFilter fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, lab⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.hySumMem y', lowIntFilterUpwards lab, ?_⟩
  simp only [distEq_160]
  exact (h.tendstoGtDist rep).eventually_le_const close
/-- 逐步推得 L2F.FilterDist R.U (S.hySumMem y) 等条件。 -/
theorem InlH.supEqEq_11 (h : S.InlH y x.1) : L2F.FilterDist R.U (S.hySumMem y) ∧ S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem y) = S.supId x := by
  refine ⟨h.lamGt, dist_eq_zero.1 ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtDist h.lamGt (InlH.lamGt (S.inlCondRep x))
  simp only [distEq_160] at lim
  exact (tendsto_nhds_unique lim (h.tendstoGtDist (S.inlCondRep x))).trans (dist_self _)
/-- 化简后得到 MetricSpaceMatrixSlData S.supId。 -/ theorem supEq_8 : MetricSpaceMatrixSlData S.supId := by
  refine ⟨fun x z => ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtLim (InlH.lamGt (S.inlCondRep x)) (InlH.lamGt (S.inlCondRep z))
  simp only [matrixEq_551] at lim
  exact tendsto_nhds_unique lim (InlH.tendstoGtLim (S.inlCondRep x) (S.inlCondRep z))
/-- 化简后得到 (S.supId x).mom1 = 0。 -/ theorem supEqEqZero (x : S.X) : (S.supId x).mom1 = 0 := by
  have lim := S.hyperfilterNeMul.tendstoGtLim2 (InlH.lamGt (S.inlCondRep x))
  simp only [lamEq_87] at lim
  exact tendsto_nhds_unique lim (S.inlCondRep x).1.mean.tendsto_div_nhds_zero
/-- 改写后证明 S.supId 的单射性。 -/ theorem injSup : Function.Injective S.supId := fun x z h =>
  dist_eq_zero.1 (by rw [← supEq_8.distEq_32, h, dist_self])
/-- 证明 S.idlInc T ≤ S.idlInc T'。 -/ private theorem monotoneInc (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.idlInc T ≤ S.idlInc T' :=
  S.hyperfilterNeMul.clsIffTendsto.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (relEqZero hi).symm))
/-- 给出 S.idlInc (fun i => (y i).step (b i)) 的上界。 -/ theorem InlH.idealInclusionLeCls (h : S.InlH y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') : S.idlInc (fun i => (y i).step (b i)) ≤ (S.supId x).step β := by
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine le_iInf₂ fun c hc => monotoneInc ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)
/-- 逐步推得S.supId的比较关系。 -/ theorem InlH.supEqLeIdealInclusion (h : S.InlH y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) : (S.supId x).step β ≤ S.idlInc fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine (iInf₂_le c hc').trans (monotoneInc ?_)
  filter_upwards [hb.eventually_le_const hc, S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)
/-- 证明 c ≤ S.lam i * R.J i。 -/ private theorem cLeLam_2 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendstoGtLam_3.atTop_mul_atTop₀ UFTopUnif.tendstoFilter).eventually_ge_atTop c
/-- 构造满足下确界条件的 C。 -/ private theorem mat24.filterLeDeg (h : S.mat24 T) (h' : S.mat24 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', cLeLam_2 (S := S) 4] with i hi hi' four
  have main := S.d.degBd (h.word i) (h'.word i)
  have polyMvP2 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith
/-- 逐步推得 S.mat24 (T ⊔ T')。 -/ theorem mat24.smEqTop (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊔ T') :=
  ⟨fun i => AGG.smsSup (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (AGG.smsInf (h.word i) (h'.word i))))⟩
/-- 逐步推得 S.mat24 (T ⊓ T')。 -/ theorem mat24.degLeN (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊓ T') :=
  ⟨fun i => AGG.smsInf (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (AGG.smsSup (h.word i) (h'.word i))))⟩
/-- 选取 C 使 |S.d.deg (T i)| ≤ C * (S.lam i * R.J i)。 -/ private theorem mat24.filterLeLam (h : S.mat24 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) := h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith
/-- 改写后证明极限的等式。 -/ theorem mat24.tendstoGtDeg (h : S.mat24 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.rHEqSupp T)) := by
  obtain ⟨C, hC⟩ := h.filterLeLam
  refine tendstoTendstoGt R.U (C := C) ?_
  filter_upwards [hC, cLeLam_2 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]
/-- 化简后得到 BinFm.IntStep (L2F.ofLatEl U) 1。 -/ private theorem ceilNonposOne (U : S.A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by simp), L2F.stepEqBot3 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [L2F.stepEqBot2, low, high]
/-- 逐步推得左端元素属于 Set.Icc (0 : ℝ) (S.lam i)。 -/ private theorem lamMemIcc (T : S.sa3) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FMS.rank (T i) := CRL.padicNonneg (T i)
  have h₁ : FMS.rank (T i) ≤ 1 := (CRL.leTopNonnegLe (T i)).trans_eq (TransIsLtOne.matE7 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity), (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩
/-- 分情况证明 BinFm.IntStep (S.lamAbs T i) (S.lam i)。 -/ theorem supportMonomLam (T : S.sa3) (i : ℕ) : BinFm.IntStep (S.lamAbs T i) (S.lam i) := by
  have lab := (ceilNonposOne (T i)).smul (S.lam i)
  have shift := lamMemIcc T i
  refine ⟨?_, ?_, lab.exComputableCase.high _ ?_⟩
  · simpa only [lamAbs, Int.cast_neg] using (lab.natAbsA (-⌊(S.lam i : ℝ) * FMS.rank (T i)⌋)).1
  · rw [lamAbs, L2F.natAbsEqStep, L2F.arLeftMat, L2F.zEqCone]
    split_ifs
    · exact L2F.constEqTop2 (by linarith [shift.2])
    · exact L2F.stepEqTop _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]
/-- 求出 (S.lamAbs T i).mom1 的等价表达式。 -/ private theorem fractEq_2 (T : S.sa3) (i : ℕ) : (S.lamAbs T i).mom1 = Int.fract (S.lam i * FMS.rank (T i)) := by
  rw [lamAbs, L2F.natAbsEqAdd, L2F.mul2, L2F.matIdEq, TransIsLtOne.matE7, Int.fract, FMS.subCardEq, NNReal.coe_natCast]
  ring
/-- 求出 S.d.D (S.lamAbs T i) 的等价表达式。 -/ private theorem lamEq_47 (T : S.sa3) (i : ℕ) : S.d.D (S.lamAbs T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [lamAbs, S.d.natAbsEqMul2, S.d.degE, NNReal.coe_natCast, mul_neg]
/-- 改写后证明 S.IntLog (S.lamAbs T)。 -/ private theorem mat24.wordSmul (h : S.mat24 T) : S.IntLog (S.lamAbs T) := by
  refine ⟨fun i => ((AGG.IsFinGenerated.adjTop (h.word i)).smul _).natAbsA _, ⟨S.lam, supportMonomLam T, TransIsLtOne.lamEqFilter S⟩,
    TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [fractEq_2, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.filterLeLam
    refine .of_bound C ?_
    filter_upwards [hC, TransIsLtOne.lamPos S] with i hi pos
    rw [lamEq_47, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)
/-- 改写后证明 S.InlH (S.lamAbs T) (S.isAlgIsRing T).1。 -/ theorem mat24.inlCond_3 (h : S.mat24 T) : S.InlH (S.lamAbs T) (S.isAlgIsRing T).1 := by
  obtain ⟨w, hw⟩ := h.wordSmul.idealBd2 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (supportMonomLam T i).exComputableCase.filterLeB (Nat.cast_nonneg _) (TransIsLtOne.matE7 S.A).le⟩
  have bdd : w ∈ S.lam5 1 := ⟨_, hw, .of_forall fun i => by simpa using supportMonomLam T i⟩
  have ex : ∃ x : S.X, S.InlH (S.lamAbs T) x.1 := ⟨⟨w, lam5.powDvdIdeal bdd⟩, hw⟩
  rw [isAlgIsRing, dite_eq_left ex]
  exact ex.choose_spec
/-- 用线性估计证明 S.ht (S.lamAbs T) = -S.rHEqSupp T。 -/ theorem mat24.negCongrEq (h : S.mat24 T) : S.ht (S.lamAbs T) = -S.rHEqSupp T := by
  refine subEqZeroAbsNonposIffGt (h.tendstoGtDeg.neg.congr' ?_)
  filter_upwards [S.lamBound_3] with i h₁
  rw [lamEq_47, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]
/-- 证明 S.D (S.isAlgIsRing T) ≤ -S.rHEqSupp T。 -/
theorem mat24.inlCondTransEqLe (h : S.mat24 T) : S.D (S.isAlgIsRing T) ≤ -S.rHEqSupp T := (S.csInfLeInlCondLe h.inlCond_3).trans_eq h.negCongrEq
/-- 求出 S.hySumMem (S.lamAbs T) i 的等价表达式。 -/ private theorem natAbsEq_27 (T : S.sa3) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.hySumMem (S.lamAbs T) i =
    (L2F.ofLatEl (T i)).shift (-(((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine L2F.ext (funext fun a => ?_)
  rw [stepEq_64 _ hi, lamAbs, L2F.natAbsEqStep, L2F.natAbsEqStep, L2F.stepBd ne, NNReal.coe_natCast]
  congr 1
  field_simp
/-- 清除分母后证明极限的等式。 -/ private theorem tendstoGtLam_29 (T : S.sa3) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.idlInc T))) := by
  have small := TransIsLtOne.tendstoGtLam_5 S (f := fun i => Int.fract (S.lam i * FMS.rank (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.hyperfilterNeMul.tendstoGtTop8 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.lamBound_3] with i h₁
  rw [Int.fract, FMS.subCardEq]
  field_simp
  ring
/-- 求出 S.supId (S.isAlgIsRing T) 的等价表达式。 -/
theorem mat24.supEqEqIdealInclusion (h : S.mat24 T) : S.supId (S.isAlgIsRing T) = (L2F.ofLatEl (S.idlInc T)).negShift := by
  rw [← h.inlCond_3.supEqEq_11.2, S.hyperfilterNeMul.limsupMonoEq (S.lamBound_3.mono fun _ => natAbsEq_27 T),
    (S.hyperfilterNeMul.natAbsEq_18 (S.hyperfilterNeMul.cls3 T).1 (tendstoGtLam_29 T).neg).2, (S.hyperfilterNeMul.cls3 T).2, L2F.negShift, L2F.matIdEq]
/-- 求出 MetricCone.matA (S.isAlgIsRing T) x 的等价表达式。 -/
theorem mat24.matrixEq_370 (h : S.mat24 T) (x : S.X) : MetricCone.matA (S.isAlgIsRing T) x = RMA.cPair (L2F.ofLatEl (S.idlInc T)) (S.supId x) := by
  rw [← supEq_8.matA, h.supEqEqIdealInclusion, L2F.negShift, L2F.mat33, supEqEqZero, mul_zero, add_zero]
/-- 以 rkDist (S.idlInc T) (S.idlInc T') 为上界。 -/
theorem mat24.distLeIdealInclusion (h : S.mat24 T) (h' : S.mat24 T') : dist (S.isAlgIsRing T) (S.isAlgIsRing T') ^ 2 ≤ rkDist (S.idlInc T) (S.idlInc T') := by
  rw [← supEq_8.distEq_32, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, ← L2F.dist19]
  exact pow_le_pow_left₀ dist_nonneg (L2F.distBd2 oneEq_61 _ _) 2
/-- 求出 (APF.RMA.box u.negShift v.negShift) 的等价表达式。 -/
private theorem addEqNegAddRevEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 改写后证明下确界的等式。 -/ theorem mat24.supEqBoxEq (h : S.mat24 T) (h' : S.mat24 T') :
    ((APF.Ultralimits.MetricCone.box (S.isAlgIsRing T) (S.isAlgIsRing T')) : S.X) = (APF.Ultralimits.MetricCone.box (S.isAlgIsRing (T ⊔ T')) (S.isAlgIsRing (T ⊓ T'))) := by
  refine injSup ?_
  rw [supEq_8.box, supEq_8.box, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, (h.smEqTop h').supEqEqIdealInclusion, (h.degLeN h').supEqEqIdealInclusion, addEqNegAddRevEq, addEqNegAddRevEq,
    S.idealInc, S.idealInc2, L2F.iInfMonoEq]
end IndepH
end APF.Ultralimits
end
end

section -- P.M59858
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA PrimesMass
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 将 g、oneBound_33 等组织成一组数据。 -/
structure ProjectiveVarietiesRealCondData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjVarsAux
  oneBound_33 : ∀ v, N v = 0 → g v = 1
  hRealCondGt : ∀ v δ, R.RealCond_2 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : unifOnA) • Z γ) δ)
  mvPolyAux_7 : ℕ → S.A.M.F
  rep : S.InlH mvPolyAux_7 (S.inlLeDist a (S.K Z w)).1
  ht : S.ht mvPolyAux_7 ≤ S.D (S.K Z w)
  E : ℕ → AGG.SuppDeg S.A k
  exIsFac : ∀ i v, (E i).exIsFac v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • mvPolyAux_7 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  diteEqLeftConstEq : ∀ i, (E i).H = H
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}
/-- 选取 g 使 (u = 0 → g = 1)。 -/ private theorem logBd8 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjVarsAux, (u = 0 → g = 1) ∧
      ∀ δ, R.RealCond_2 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have statement_eq_proof_type : Z α + (fun _ => u : unifOnA) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [statement_eq_proof_type, Function.update_eq_self, one_smul]
    exact .reflA _
  · have small : R.BelowA (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (hZImpl.addGtLog γ).finEqRk.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
      refine measureReal_mono ?_
      intro ω hω
      change |(u : ℝ)| * Real.exp (z α i) / R.J i < |((u * Z γ i ω : ℤ) : ℝ)| at hω
      change Real.exp (z γ i) < |(Z γ i ω : ℝ)|
      refine lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨hElimGt, law⟩ := UFTopUnif.updateGt_3 hZImpl α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ hNeA.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hZImpl.1 hElimGt.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩
/-- 化简后得到关于Nonempty的断言。 -/ theorem logBoundRep (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.ProjectiveVarietiesRealCondData Z α γ w k N a) := by
  choose g oneBound_33 hRealCondGt using fun v => logBd8 hZImpl hNeA hz (N v)
  obtain ⟨y, rep, least⟩ := S.inlCondEq (S.K Z w)
  obtain ⟨mvPolyAux_7, coeffEqAeval, height, -, lab⟩ := rep.inlLeDist a
  let D : ℕ → BinFm.Data S.A.M k := fun i =>
    { g := fun v => matZ ℚ (exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v v' h => by simpa [matZ] using hN.ne h.symm
      z := fun v => g v i • mvPolyAux_7 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => TransIsLtOne.mapTopBot (lab i) (g v i) }
  let E : ℕ → AGG.SuppDeg S.A k := fun i =>
    { D i with
      exIsFac := fun v => exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (coeffEqAeval.1.fin i).valStrictBd (g v i)
      H := Finset.univ.sup fun v => maxAbs (exMvIdeal (N v))
      bound := fun v => Finset.le_sup (f := fun v => maxAbs (exMvIdeal (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, oneBound_33, hRealCondGt, mvPolyAux_7, coeffEqAeval, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _, fun _ => rfl⟩⟩
namespace ProjectiveVarietiesRealCondData
variable {S} (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
/-- 化简后得到S.InlH的等式。 -/ private theorem inlCondGt_2 (v : Fin k) : S.InlH (fun i => (F.E i).z v) (F.g v • S.inlLeDist a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.valStrictBd (F.g v)).1
/-- 化简后得到 OneMod S F.E N F.H (k * (2 * a + 1))。 -/ private theorem oneInf : OneMod S F.E N F.H (k * (2 * a + 1)) where
  exIsFac := F.exIsFac
  adm v := (F.inlCondGt_2 v).1
  range := (lamBd12 S (2 * a)).mono fun i hi => by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  diteEqLeftConstEq := F.diteEqLeftConstEq
/-- 改写后证明关于S.KillingSm的断言。 -/ private theorem updateZMod_3 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {E} (hE : R.FilterPrimesPrimes Z E) (v : Fin k) :
    S.KillingSm (F.g v • S.K Z w) (updateZMod_2 S E α γ w (N v)) := by
  rw [S.impSmulGt Z _ w fun δ => ⟨_, hZImpl.addGtLog δ⟩]
  exact S.overEqUnfoldGt (fun δ => ⟨_, (hZImpl.smul (F.g v)).addGtLog δ⟩)
    ((updateGt_5 hE hNeA (N v)).fEqIsBigO fun δ => (F.hRealCondGt v δ).symm) w
/-- 逐步推得极限的等式。 -/ private theorem tendstoGtDist_12 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {E} (hE : R.FilterPrimesPrimes Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.reduceFil p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p)) / S.lam p.1) R.filterPrimes
      (𝓝 (k * dist (S.K Z w) (S.inlLeDist a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p => dist (S.A.reduceFil p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p) / S.lam p.1)
      R.filterPrimes (𝓝 (dist (S.K Z w) (S.inlLeDist a (S.K Z w)))) := fun v =>
    ((S.valLePow3.distEq_85 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (resGt (F.inlCondGt_2 v)).tendstoGtDist (F.updateZMod_3 hZImpl hNeA hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v
/-- 改写后证明极限的等式。 -/ private theorem tendstoGtRes_2 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, RMA.radius (S.A.reduceFil p.2 ((F.E p.1).z v))) / S.lam p.1) R.filterPrimes (𝓝 (k * idealEqLog (S.inlLeDist a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => RMA.radius (S.A.reduceFil p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.filterPrimes (𝓝 (idealEqLog (S.inlLeDist a (S.K Z w)))) := fun v => by
    rw [idealEqLog, ← S.valLePow3.distEq_85 (F.g v), S.valLePow3.valEqZero4]
    exact (resGt (F.inlCondGt_2 v)).tendstoGtLam
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v
end ProjectiveVarietiesRealCondData
/-- 逐步推得 let z₀。 -/ theorem distInlCond (hn : 0 < R.n) (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
    (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : unifOnA) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ lowOnePt, R.MesUnif (s₂ • Z α + s₁ • Z γ) lowOnePt) : let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 ∧ (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) ∧
      k * idealEqLog z₀ ^ 2 - m - k * tendstoGtCoeff * idealEqLog z₀ ≤ idealEqLog x * idealEqLog z₀ ∧ idealEqLog x ≤ k * idealEqLog z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ tendstoGtCoeff + √(2 * m / k) := by
  intro z₀ tendstoGtCoeff m
  have unit := hs.mono fun _ hi => hi.1
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 evalEqZero_3.2
  obtain ⟨x, y, rep, fibre⟩ := F.oneInf.filterE2 h₁ h₂ hs
  have hx := F.oneInf.polyE hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.KillingSm _ (updateZMod S E α γ w s₁ s₂) := S.overEqUnfoldGt (evalEqZero_3.mvPDvdEval hNeA h₂ unit hL).1 (hE.mvPDvdEval hNeA h₂ unit) w
  have norm : idealEqLog (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = idealEqLog z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk]
    exact (S.valLePow3.matrixEqMin (evalEqZero_3.mvPDvdEval hNeA h₂ unit hL) w w).trans (S.valLePow3.matrixEqMin evalEqZero_3 w w).symm
  have evalBd := distBound_135 S hN (fun v p => S.A.reduceFil p.2 ((F.E p.1).z v)) (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, opTgt⟩ := comapSmId7 hk hx hz (evalBd.mono fun _ hp => hp.1) (F.tendstoGtDist_12 hZImpl hNeA hE)
    (by simpa only [← sub_div] using (tendstoGtLam4 S fun j => w (α, j)).sub (tendstoGtLam4 S fun j => w (γ, j)))
    (univBd2 S w hE hNeA hN h₂ unit) (updateZModBound S w hn hE hNeA hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, opTgt⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (MetricCone.matLeMul _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendstoGtLam F.tendstoGtRes_2 (evalBd.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.shortLipschitzWithLe a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end IndepH
end APF.Ultralimits
end
end

section -- P.M90239
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} {S : IndepH R}
/-- 以 fun v => -((v : ℕ) : ℤ) 定义此量。 -/ def rangeBd (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
/-- 利用外延性证明 (rangeBd k) 的单射性。 -/ theorem injectiveGtZMod_2 (k : ℕ) : Function.Injective (rangeBd k) := fun v w h => by
  simp only [rangeBd] at h
  exact Fin.ext (by omega)
/-- 用valSr定义 den。 -/ def den : valSr → unifOnA
  | .fin _ => 1
  | .inf u => coeffEqSupp u
/-- 求出 𝔭.natDeg X Y 的等价表达式。 -/ theorem evalE11 (𝔭 : valSr) (X Y : smVarieties) : 𝔭.natDeg X Y = den 𝔭 • X + 𝔭.finInf • Y := by
  cases 𝔭 <;> simp [valSr.natDeg, den, valSr.finInf]
/-- 证明 R.FilterExp2 𝔭.finInf 等条件。 -/ theorem finInfDen {𝔭 : valSr} (h : 𝔭.SrLam R) : R.FilterExp2 𝔭.finInf ∧ R.FilterExp2 (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, UFTopUnif.cGt 1⟩, ⟨UFTopUnif.cGt 1, h.2.1⟩]
/-- 用多项式估计证明 den 𝔭 i ≠ 0 等条件。 -/ theorem denNeIsCoprime {𝔭 : valSr} (h : 𝔭.SrLam R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.finInf i) (den 𝔭 i) ∧ ∀ v, 𝔭.finInf i ≠ rangeBd k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]
/-- 证明对数的比较关系。 -/ theorem tendstoGtLog {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R := h.2.1.filterGtLog
/-- 以 g 为上界。 -/ theorem powLeG_3 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.InlH y x.1) (hz : S.InlH z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * RMA.radius (y i).negShift ^ 2 -
      k * (L i * RMA.radius (z i).negShift * RMA.radius (y i).negShift) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤ G i) :
    l * idealEqLog x ^ 2 - k * (l * idealEqLog c * idealEqLog x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (IndepH.InlH.tendstoGtLam hy).2.1
  have nz := (IndepH.InlH.tendstoGtLam hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (IndepH.IntLog.tendstoBound_3 hy.1).1).sub ((IndepH.IntLog.tendstoBound_3 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.ProjectiveVarietiesRealCondData Z α γ w (k + 1) (rangeBd k) a)
/-- 以 ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ 定义此量。 -/ abbrev mulMemMap (S : IndepH R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
/-- 改写后证明关于半径的断言。 -/
theorem mvPolyAux_448 (i : ℕ) : RangeHeightNormTrivData S.d (F.E i) (mulMemMap S a i) (S.d.D (F.mvPolyAux_7 i)) (RMA.radius (F.mvPolyAux_7 i).negShift) where
  exIsFac v := by rw [F.exIsFac, rangeBd, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.actAbsEq _ (F.rep.1.fin i)
  norm v := by
    have isMaxIffAlgMap : (F.g v i • F.mvPolyAux_7 i).negShift = F.g v i • (F.mvPolyAux_7 i).negShift := by
      rw [GsGeo.arLeftMat, L2F.negShift, GsGeo.sgMatEq]; rfl
    rw [F.z, isMaxIffAlgMap, RMA.radius, RMA.radius, ← dist_smul (F.g v i) (F.mvPolyAux_7 i).negShift 0, GsGeo.arLeftMat _ _ 0, GsGeo.exFilter]
/-- 改写后证明 (F.E i).z 0 = F.mvPolyAux_7 i。 -/ theorem mvPolyEq_187 (i : ℕ) : (F.E i).z 0 = F.mvPolyAux_7 i := by
  rw [F.z, F.oneBound_33 0 rfl, Pi.one_apply, one_smul]
/-- 化简后得到极限的等式。 -/ theorem tendstoGtLam7 : Tendsto (fun i => log7 S.c₀ (k + 1) (mulMemMap S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.diteEqLeftConstEq]
  exact tendstoGtLam_16 _ _ _ (lamBd12 S (2 * a))
variable {x : S.X} {y : ℕ → S.A.M.F}
/-- 改写后证明乘方的比较关系。 -/ theorem valuationSubringBound_6 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (u i, 1))) :
    (valSr.fin u).depth R * idealEqLog x ^ 2 - k * ((valSr.fin u).depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ (valSr.fin u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.fin u)).ν (S.inlLeDist a (S.K Z w))) := by
  have zero : (valSr.fin 1).depth R = 0 := by
    simpa [valSr.depth, valSr.u, UFTopUnif.logLeRk2] using UFTopUnif.limsupReal (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have mvP4 := S.valuationSubringEq_4 u 1 u 1 x (S.inlLeDist a (S.K Z w)) (by simp) hu zero (UFTopUnif.cGt 1) (by simp)
  rw [Nat.cast_one, one_smul] at mvP4
  rw [← mvP4]
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1 (S.tendstoGtMvPoly_2 hu.2.1 hy F.rep) (tendstoGtLam7 F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [mvPolyEq_187, valSr.u] using (mvPolyAux_448 F i).fin S.hA.clsA3 hi
/-- 清除分母后证明乘方的比较关系。 -/ theorem valuationSubringBound_4 {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (1, u i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) :
    (valSr.inf u).depth R * idealEqLog x ^ 2 - k * ((valSr.inf u).depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (S.inlLeDist a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) := hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ((k + 1) * mulMemMap S a i) ∧ BinFm.IntStep (F.mvPolyAux_7 i) (mulMemMap S a i) ∧
      (((k + 1) * mulMemMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (mulMemMap S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, lamBd12 S (2 * a)] with i e hi hr
    have facBd : (((k + 1) * mulMemMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, facBd, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) facBd, ?_⟩
    · simpa [BinFm.Data.sumR, F.range, mulMemMap] using e.2
    · simpa only [mvPolyEq_187, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendstoGtLog hu).1.mul
    ((S.infAux_3 hu).logBd16 x (S.inlLeDist a (S.K Z w)) y F.mvPolyAux_7 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1
    (G := fun i => S.d.logBd16 (y i) (F.mvPolyAux_7 i) ((k + 1) * mulMemMap S a i) (mulMemMap S a i) (u i)) (lim.congr' ?_)
    (tendstoGtLam7 F) k ?_
  · filter_upwards [log] with i hi
    simp only [valSr.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [mvPolyEq_187, valSr.u] using (mvPolyAux_448 F i).degLeN S.hA.clsA3 hi
/-- 利用单调性证明乘方的比较关系。 -/ theorem depthBound_3 {𝔭 : valSr} (h : 𝔭.SrLam R) (hy : S.InlH y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (𝔭.finInf i, den 𝔭 i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) :
    𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.K Z w) * idealEqLog x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a (S.K Z w))) := by
  have main : 𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.inlLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ 𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a (S.K Z w))) := by
    cases 𝔭
    exacts [valuationSubringBound_6 F h hy (e.mono fun _ => And.left), valuationSubringBound_4 F h hy e]
  have depth := (tendstoGtLog h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.shortLipschitzWithLe a _, S.csInfLeInlCondLe hy, F.ht]
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end

section -- P.M27901
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UFTopUnif} (S : IndepH R) {f : ℕ → ℝ}
/-- 利用单调性证明 f i ≤ R.J i ^ (n + 1)。 -/ theorem powBoundAux_252 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, UFTopUnif.tendstoFilter.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))
/-- 逐步推得 f i ≤ R.J i。 -/ theorem sqrtBd4 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have facBd := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (UFTopUnif.tendstoFilter (R := R))).eventually_ge_atTop C
  filter_upwards [hC, facBd, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num
/-- 逐步推得 (S.lam i : ℝ) ^ 2 ≤ R.J i。 -/ theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, TransIsLtOne.oneBound_6 R] with i hi hJA
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _)
variable {S} in
/-- 利用单调性证明乘方的等式。 -/ theorem logEqFilter {y} (h : S.IntLog y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lamLePow_3 S, TransIsLtOne.oneBound_6 R] with i hi hJA
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr
/-- 证明极限的等式。 -/ theorem tendstoGtLam_19 (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (TransIsLtOne.tendstoGtLam_2 S))
variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}
/-- 化简后得到极限的等式。 -/ theorem tendstoGtLam_9 (hP : (valSr.fin P).SrLam R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlH y x.1) {n}
    (hn : S.IntegralEqFilterCond P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.surjIffVal (.fin P)).limTop x (S.mvPEqEval P n))) := by
  refine ((S.finAux_3 hP).hTendstoGt x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, IndepH.primeFactorsMemSingletonEq, Finset.sum_singleton, mul_div_mul_left _ _ log]
/-- 改写后证明极限的等式。 -/ theorem tendstoGtLam_22 (hP : (valSr.fin P).SrLam R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlH y x.1)
    (hy' : S.InlH y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).isUnitIffEval (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.surjIffVal (.fin P)).limTop x ((S.surjIffVal (.fin P)).ν z))) := by
  obtain ⟨valLePow, e⟩ := (S.finAux_3 hP).inlCond_2 z y' hy'
  rw [e]
  refine (tendstoGtLam_9 hP hℓ hy valLePow).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]
/-- 用线性估计证明R.FilterH的等式。 -/ theorem filterCondGtFin_3 (x z : S.X) : R.FilterH fun P => S.valLePow3.HZCond (.fin P) x z := by
  have hy := S.inlCondRep x
  have hy' := S.inlCondRep z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', isIntIff, hLamBd4⟩ := hy'.1.range
  have both : ∀ i, BinFm.IntStep (S.rep x i) (ρ i + ρ' i + 1) ∧ BinFm.IntStep (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (isIntIff i).mono (by omega)⟩
  have small := IndepH.scalarColumnImageLeDist (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [sqrtBd4 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), powBoundAux_252 (logEqFilter hy.1),
      powBoundAux_252 (logEqFilter hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((UFTopUnif.primesEq small).depGt UFTopUnif.filterCondGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.finAux_3 hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendstoGtLam_9 hP eq hy hn).add (tendstoGtLam_9 hP eq hy' hn)).sub (tendstoGtLam_19 S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_9 (x := (APF.Ultralimits.MetricCone.box x z)) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, TransIsLtOne.oneBound_6 R] with i hi hJA
  have col := S.d.scalarBd3 one_pos (hy.1.fin i) (hy'.1.fin i) (suppMonomialIff.2 (both i).1)
    (suppMonomialIff.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hJA) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)
/-- 证明像集的等式。 -/ theorem filterCondGtFin_2 {σ : Type} [Fintype σ] {Z : σ → smVarieties} (hZImpl : LimitGeometry.FamA R Z) :
    R.FilterH fun P => S.valLePow3.RampProfiles (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have rangeUnion := UFTopUnif.FilterH.tailGt count fun a _ => UFTopUnif.FilterH.tailGt count fun b _ =>
    filterCondGtFin_3 (S.K Z a) (S.K Z b)
  exact (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ =>
    S.valLePow3.rangeAux_36 hP hZImpl (S.valLePow3.continuousContinuousId hP hZImpl dense h)
end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end

section -- P.M92612
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
/-- 改写后证明 K * R.J i ^ s ≤ ε * R.J i ^ t。 -/ theorem UFTopUnif.powBoundAux_359 (R : UFTopUnif) (K : ℝ) {s t ε : ℝ} (h : s < t) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * R.J i ^ t := by
  have lim : Tendsto (fun i => K * R.J i ^ (-(t - s))) (R.U : Filter ℕ) (𝓝 (K * 0)) :=
    ((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp UFTopUnif.tendstoFilter).const_mul K
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hε, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  have e : R.J i ^ s = R.J i ^ (-(t - s)) * R.J i ^ t := by rw [← Real.rpow_add hJA]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hJA.le t)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 证明极限的等式。 -/ theorem tendstoGtLam_27 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
/-- 证明 1 ≤ (S.lam i : ℝ) 等条件。 -/ theorem oneLeLam_3 : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ (S.lam i : ℝ) ∧ 1 ≤ R.J i ∧ (S.lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ) := (S.tendstoGtLam_27.eventually_ge_atTop 1).and
    ((UFTopUnif.tendstoFilter.eventually_ge_atTop 1).and (S.lamLeExp.filter_mono R.hU))
/-- 证明 (S.lam i : ℝ) ^ 2 * R.J i 为正。 -/ theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [S.oneLeLam_3] with i ⟨hl, hJA, _⟩
  positivity
/-- 给出 K * R.J i ^ s 的上界。 -/ theorem powLeLam_11 (K : ℝ) {s ε : ℝ} (h : s < 1) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [R.powBoundAux_359 K h hε, S.oneLeLam_3] with i hi ⟨hl, hJA, _⟩
  rw [Real.rpow_one] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)) hε.le)
/-- 以 ε * ((S.lam i : ℝ) ^ 2 * R.J i) 为上界。 -/ theorem logBound_146 {C B a ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R.J i ^ (1 / 2 : ℝ) →
      C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.powLeLam_11 (C * (8 * (2 + B * a) ^ (1 / 8 : ℝ))) (s := 3 / 4) (by norm_num) hε, S.oneLeLam_3]
    with i hi ⟨hl, hJA, hLamEqDivEqMulInv⟩ ρ h0 hρ
  have J0A : 0 < R.J i := by positivity
  have facBd : ρ * (S.lam i * R.J i) ≤ R.J i ^ (2 : ℝ) := calc
    _ ≤ R.J i ^ (1 / 2 : ℝ) * (R.J i ^ (1 / 2 : ℝ) * R.J i ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
      gcongr
      exact hLamEqDivEqMulInv.trans (Real.rpow_le_rpow_of_exponent_le hJA (by norm_num))
    _ = _ := by rw [← Real.rpow_add J0A, ← Real.rpow_add J0A]; norm_num
  have arg : 2 + ρ * B * (a * (S.lam i * R.J i)) ≤ (2 + B * a) * R.J i ^ (2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left facBd (mul_nonneg hB ha)
    have := Real.one_le_rpow hJA zero_le_two
    linarith
  have log : Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤ 8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ) := by
    refine (Real.log_le_log (by positivity) arg).trans ((Real.log_le_rpow_div (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 8)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul J0A.le]
    norm_num
    ring
  refine le_trans ?_ hi
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ C * R.J i ^ (1 / 2 : ℝ) * (8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ)) := mul_le_mul (by gcongr) log (Real.log_nonneg (by
          have : 0 ≤ ρ * B * (a * (S.lam i * R.J i)) := by positivity
          linarith)) (by positivity)
    _ = _ := by
      rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add J0A]
      ring
/-- 给出 C * r ^ 3 * Real.log (2 * r) 的上界。 -/ theorem rLeLam_2 {C e ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, 0 ≤ r → r ≤ e * S.lam i → C * r ^ 3 * Real.log (2 * r) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.powLeLam_11 (C * (2 * e ^ 4)) (s := 1 / 5) (by norm_num) hε, S.oneLeLam_3]
    with i hi ⟨hl, hJA, hLamEqDivEqMulInv⟩ r h0 hr
  have pow : (S.lam i : ℝ) ^ 4 ≤ R.J i ^ (1 / 5 : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hLamEqDivEqMulInv 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_trans ?_ hi
  calc _ ≤ C * r ^ 3 * (2 * r) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ = C * (2 * r ^ 4) := by ring
    _ ≤ C * (2 * (e * S.lam i) ^ 4) := by gcongr
    _ = C * (2 * e ^ 4) * (S.lam i : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr
/-- 逐步推得极限的等式。 -/ theorem tendstoGtMax_2 (a : ℝ≥0) :
    Tendsto (fun i => ((max 1 ⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 a) := by
  have up : Tendsto (fun i => (a : ℝ) + (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 (a + 0)) := S.tendstoGtLam_27.inv_tendsto_atTop.const_add _
  rw [add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_ <;>
    filter_upwards [S.oneLeLam_3] with i ⟨hl, _, _⟩
  · rw [le_div_iff₀ (by positivity), Nat.cast_max]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  · have h0 : (0 : ℝ) ≤ a * S.lam i := by positivity
    rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity), Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one h0).le
/-- 改写后证明 f i ≤ c' * S.lam i。 -/ theorem lamBound_33 {f : ℕ → ℝ} {c c' : ℝ} (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 c))
    (hc : c < c') : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ c' * S.lam i := by
  filter_upwards [h.eventually_le_const hc, S.oneLeLam_3] with i hi ⟨hl, _, _⟩
  rwa [div_le_iff₀ (by positivity)] at hi
end IndepH
end APF.Ultralimits
end
end

section -- P.M94539
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
/-- 用线性估计证明 ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) 等条件。 -/ theorem suppMonomialBd {A : AGG} {d : ArakDeg A} {C : ℝ} (hG : d.PrimesLog3 C) {k : ℕ} (hk : 2 ≤ k) (E : AGG.SuppDeg A k)
    (off : E.saMvP (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧ (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.saMvP (atTopElim (ℓ, 1)) → A.IsFinGenerated z' → BinFm.IntStep z' ρ →
      RMA.radius (E.rHBd (atTopElim (0, 1))).negShift ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))) * RMA.radius (E.rHBd (atTopElim (0, 1))).negShift - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.rHBd (atTopElim (ℓ, 1))) ((A.pl ℓ).isUnitIffEval z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ sumFinAux fin int => ?_⟩
  simp only [atTopElim, Int.cast_zero, Int.cast_one] at sumFinAux ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) sumFinAux fin int
  have addBd2 := BinFm.addBd2 A.mass E.toData hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z' ((k : ℝ≥0)⁻¹ • E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero, NNReal.coe_natCast] at addBd2
  linarith [mul_le_mul_of_nonneg_right short (RMA.valNN (E.rHBd (0, 1)).negShift)]
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
/-- 改写后证明 (F.E i).saMvP (atTopElim (s, 1))。 -/ theorem dAux3 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).saMvP (atTopElim (s, 1)) := by
  refine ⟨fun e => by simpa [atTopElim] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).degNeEval v (atTopElim (s, 1)) = (s - N v : ℤ) := by
    simp [BinFm.Data.degNeEval, (F.E i).cast, F.exIsFac, matZ, atTopElim, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)
/-- 以 R.J i ^ 4 为上界。 -/ theorem logLePow_57 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).sumR ^ 2 * Real.log (2 * (F.E i).H * (F.E i).sumR) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto UFTopUnif.tendstoFilter).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((logEqFilter F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.actAbsEq _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := TransIsLtOne.addEqFilter (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((TransIsLtOne.lamEqFilter S).const_mul_left _) 0
    refine .of_bound' ((sqrtBd4 (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [BinFm.Data.sumR, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).sumR : ℝ) = (2 * F.H * (F.E i).sumR : ℕ) := by norm_cast
    rw [F.diteEqLeftConstEq, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine powBoundAux_252 (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀
/-- 逐步推得距离的比较关系。 -/ theorem filterLeFin (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.InlH y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).rHBd (atTopElim (0, 1))) : R.FilterH fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (P i, 1))) →
      idealEqLog x₀ ^ 2 / k - dist (S.inlLeDist a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * idealEqLog x₀ ≤
        (S.surjIffVal (.fin P)).limTop x ((S.surjIffVal (.fin P)).ν (S.inlLeDist a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    suppMonomialBd S.hA.stepBd2 hk (F.E i) (by simpa [atTopElim] using dAux3 F (fun v => (hN v).ne') i)
  have small := R.powBoundAux_58 τ₀ (.of_forall nonneg) ((logLePow_57 F).mono fun i hi s => (sum i s).trans hi)
  refine ((UFTopUnif.primesEq small).depGt UFTopUnif.filterCondGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, opTgt, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (idealEqLog x₀)) := hy₀.tendstoGtLam.2.1
  have completionE := (IndepH.InlH.tendstoGtDist_5 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (TransIsLtOne.tendstoGtLam_2 S))
  have left := (((norm.pow 2).div_const k).sub (completionE.mul norm)).sub (tendstoGtLam_19 S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_22 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, sqrtBd4 hρ, TransIsLtOne.oneBound_6 R] with i ⟨eq, hτ⟩ e e₀ h₁ hJA
  have main := law i (ℓ i) (F.mvPolyAux_7 i) (ρ i) (dAux3 F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ hJA two_ne_zero
  have triA := mul_le_mul_of_nonneg_right ((dist_triangle (F.mvPolyAux_7 i) (y' i) _).trans (add_le_add le_rfl (opTgt i)))
    (RMA.valNN (y₀ i).negShift)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := RMA.radius (y₀ i).negShift ^ 2 / k -
    (dist (F.mvPolyAux_7 i) (y' i) + 2) * RMA.radius (y₀ i).negShift - 2) (by linarith) (by positivity))
  ring
end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end

section -- P.M70859
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} {S : IndepH R}
/-- 以 (X ^ 2 - k * (n * X)) / (k + 1) 为上界。 -/
theorem sumBound_40 {n X m tendstoGtCoeff k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tendstoGtCoeff * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n)) * (k + 1) = (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * tendstoGtCoeff * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]
/-- 给出 v.limTop x (v.ν z) - v.limTop x (v.ν z') 的上界。 -/ theorem subLeDist_28 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ColumnAxioms) (x z z' : S.X) :
    v.limTop x (v.ν z) - v.limTop x (v.ν z') ≤ idealEqLog x * dist z z' := by
  have zero : ∀ p, v.limTop 0 p = 0 := fun p => by simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 x p
  have := h.subLeDist_3 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.hDistBound z z') dist_nonneg)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
/-- 清除分母后证明 let z₀。 -/ theorem polyE2 (hn : 0 < R.n) {𝔭 : valSr} (hNeA : α ≠ γ) (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (hWeightedHomogComponent : 𝔭.SrLam R)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    (k : ℕ) (a : ℝ≥0) : let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ tendstoGtCoeff + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (idealEqLog z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tendstoGtCoeff * idealEqLog z₀) ≤
        𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν z₀) := by
  intro z₀ tendstoGtCoeff m
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeA hz w (injectiveGtZMod_2 k) a
  rw [evalE11] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, opTgt⟩ := S.distInlCond hn F hZImpl hNeA k.succ_pos (injectiveGtZMod_2 k) hw 𝔭.finInf (den 𝔭)
    (finInfDen hWeightedHomogComponent).1 (finInfDen hWeightedHomogComponent).2 (denNeIsCoprime hWeightedHomogComponent k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendstoGtLog hWeightedHomogComponent).2
  have bGt := S.bGt hWeightedHomogComponent
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast opTgt, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (depthBound_3 F hWeightedHomogComponent hy e) pos.le
  have distBd4 := mul_le_mul_of_nonneg_left (sumBound_40 k.cast_nonneg lower) depth
  have move : (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.inlLeDist a z₀)) / (k + 1) ≤
      (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν z₀) / (k + 1) + tendstoGtCoeff * idealEqLog z₀ := by
    have evalBd := subLeDist_28 bGt x (S.inlLeDist a z₀) z₀
    rw [dist_comm] at evalBd
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ tendstoGtCoeff)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have moveEqStep := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog z₀ * idealEqLog x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((idealEqLog x ^ 2 - k * (idealEqLog z₀ * idealEqLog x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.natAbsEqMul2, bGt.natAbsEqMul]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end

section -- P.M39996
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
open IndepH (valEqZero7)
/-- 构造满足和式条件的 ν。 -/ theorem suppEqSum {A : AGG} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).intE (n k ℓ) = 0) :
    ∃ (ν : AGG.CharZeroInj A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ valEqZero7 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ valEqZero7 (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ valEqZero7 (v k') → ℓ ∈ valEqZero7 (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ valEqZero7 (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => valEqZero7 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_, fun _ => rfl, fun isRelBind f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have disjointSpan : Pairwise fun k k' => Disjoint (valEqZero7 (v k)) (valEqZero7 (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (isRelBind h).disjoint_primeFactors (Finset.mem_subtype.1 h₁) (Finset.mem_subtype.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => disjointSpan h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (disjointSpan h) (hc ℓ k hℓ) hℓ
    rw [← e]
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) {u : ℕ → ℕ}
/-- 证明素因子集的等价条件。 -/ theorem primeFactorsIff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype
/-- 证明 Real.log ℓ / m.factorization ℓ 为正。 -/ theorem logPos5 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ valEqZero7 m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (primeFactorsIff.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)
/-- 改写后证明左端表达式等于 Real.log m。 -/ theorem factorizationEqLog_2 (m : ℕ) : ∑ ℓ ∈ valEqZero7 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp
/-- 证明 S.logFactor u n n' i 非负。 -/ theorem valueNonneg_224 (n n' : S.MvPolyAevalCond) (i : ℕ) : 0 ≤ S.logFactor u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (logPos5 h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
/-- 给出 S.logFactor u n n'' i 的上界。 -/
theorem nBound_24 (n n' n'' : S.MvPolyAevalCond) (i : ℕ) : S.logFactor u n n'' i ≤ 2 * S.logFactor u n n' i + 2 * S.logFactor u n' n'' i := by
  simp only [logFactor, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have triA := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := triA.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (logPos5 h).le]
/-- 清除分母后证明对数的比较关系。 -/ theorem distLeLog_15 (n n' : S.MvPolyAevalCond) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ valEqZero7 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤ (Real.log (u i) * S.lam i) ^ 2 * S.logFactor u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (valEqZero7 (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (logPos5 h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using logPos5 h
    field_simp
  · rw [factorizationEqLog_2, logFactor]
    field_simp
variable (hu : (valSr.fin u).SrLam R)
include hu
/-- 证明对数的等式。 -/ theorem tendstoGtLog :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((valSr.fin u).depth R)) := hu.2.1.filterGtLog.1
/-- 化简后得到 S.IntegralEqFilterCond u (fun _ _ => L2Pt.o) 等条件。 -/
theorem finEq_5 : S.IntegralEqFilterCond u (fun _ _ => L2Pt.o) ∧ (S.surjIffVal (.fin u)).ν 0 = S.mvPEqEval u fun _ _ => L2Pt.o := by
  simpa only [RMA.valEqZero10, GeoPlace.intEq] using (S.finAux_3 hu).inlCond_2 0 _ repEqZero_2
/-- 选取 n 使 S.IntegralEqFilterCond u n。 -/ theorem existsLinkFin (Γ : ℕ → Subgroup sgEquiv) (p : (S.surjIffVal (.fin u)).B)
    (hp : ∀ h : ProjVarsAux, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.IntegralEqFilterCond u n ∧ S.mvPEqEval u n = p ∧ ∀ i, ∀ ℓ ∈ valEqZero7 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.finAux_3 hu
  obtain ⟨n, valLePow, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => CAT0.distBound_87 (G := Γ i) (X := S.A.X) (valEqZero7 (u i)) (fun _ => logPos5)
    (fun ℓ => (S.A.pl ℓ).integralEqEq_5) (fun _ => L2Pt.o) (fun g ℓ => (S.A.intE3 ℓ g.1 L2Pt.o).2) (n i)
    fun g ℓ => ⟨S.A.B_pl_eq_univ ℓ ▸ Set.mem_univ _, (S.A.intE3 ℓ g.1 _).1.trans (valLePow.1 i ℓ)⟩
  choose n' h mem fix opTgt using one
  obtain ⟨existsCharZeroDet, submoduleGt_4⟩ := link.existsSmulInvSmulCastNeZero (fun i => h i) n valLePow
  have exMatFull := link.distEqPow _ _ existsCharZeroDet valLePow
  rw [← submoduleGt_4, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at exMatFull
  have close : Tendsto (S.logFactor u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.valueNonneg_224 _ _) (fun i => ?_) (by simpa using exMatFull.const_mul 2)
    rw [logFactor, logFactor, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (opTgt i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have sumGtNorm : S.IntegralEqFilterCond u n' := by
    obtain ⟨C, hC⟩ := valLePow.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.nBound_24 (u := u) n' n (fun _ _ => L2Pt.o) i]
  refine ⟨n', sumGtNorm, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.distEqPow _ _ sumGtNorm valLePow) close))
/-- 清除分母后证明对数的归属条件。 -/ theorem tendstoGtLog_11 {x : S.X} {y} {n : S.MvPolyAevalCond} (hy : S.InlH y x.1) (hn : S.IntegralEqFilterCond u n) :
    Tendsto (fun i => (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.fin u).depth R * (S.surjIffVal (.fin u)).limTop x (S.mvPEqEval u n))) := by
  refine ((tendstoGtLog hu).mul ((S.finAux_3 hu).hTendstoGt x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp
/-- 以 a * (S.lam i * R.J i) 为上界。 -/ theorem distLeLam2 {n : S.MvPolyAevalCond} (hn : S.IntegralEqFilterCond u n) {a : ℝ}
    (ha : (valSr.fin u).depth R * dist (S.mvPEqEval u n) ((S.surjIffVal (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ valEqZero7 (u i), dist (n i ℓ) L2Pt.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (valSr.fin u).depth R * dist (S.mvPEqEval u n) ((S.surjIffVal (.fin u)).ν 0) := mul_nonneg hu.2.1.filterGtLog.2 dist_nonneg
  have lim := ((tendstoGtLog hu).pow 2).mul ((S.finAux_3 hu).distEqPow _ _ hn (S.finEq_5 hu).1)
  rw [← (S.finEq_5 hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.oneLeLam_3]
    with i hi h2 ⟨hl, hJA, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.distLeLog_15 (u := u) n (fun _ _ => L2Pt.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp
end IndepH
end APF.Ultralimits
end
end

section -- P.M16449
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 构造满足距离条件的 x。 -/ theorem distGt (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R → SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) → ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (idealEqLog (S.K Z w) ^ 2 - (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.valLePow3.limTop 𝔭 x (S.valLePow3.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hNeA hZImpl hz hWeightedHomogComponent hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
    linarith [Real.log_nonneg hJA]
  set m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.inlLeDist a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendstoGtAtTop_11 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * idealEqLog (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, opTgt, elimBd4⟩ := IsCoprimeOneLeftIsCoprimeOneRightTheory.polyE2 (S := S) hn hNeA hZImpl hz' hWeightedHomogComponent hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) elimBd4⟩
/-- 选取 ρ 使 BinFm.IntStep (![x, y, z] v) ρ。 -/ private theorem existsFinCasesExacts {x y z : S.A.M.F} (hx : ∃ ρ, BinFm.IntStep x ρ) (hy : ∃ ρ, BinFm.IntStep y ρ)
    (hz : ∃ ρ, BinFm.IntStep z ρ) (v : Fin 3) : ∃ ρ, BinFm.IntStep (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]
/-- 选取 ρ 使 BinFm.IntStep (y i) ρ。 -/ private theorem InlH.lab {x : S.filterAux_6} {y} (h : S.InlH y x) (i : ℕ) : ∃ ρ, BinFm.IntStep (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩
variable {S} in
/-- 逐步推得半径的比较关系。 -/ private theorem triLeDist {x y z u v w : S.filterAux_6} {x' y' z' u' v' w'} (hx : S.InlH x' x) (hy : S.InlH y' y)
    (hz : S.InlH z' z) (hu : S.InlH u' u) (hvAux : S.InlH v' v) (hw : S.InlH w' w) (i : ℕ) :
    RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i - RMA.radius (S.triA (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧ RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i ≤
      RMA.radius (x' i) / S.lam i + RMA.radius (y' i) / S.lam i + RMA.radius (z' i) / S.lam i := by
  have evalBd := distBound_75 S.A.mass injectiveOnePoint (S.existsFinCasesExacts (InlH.lab S hx i) (InlH.lab S hy i) (InlH.lab S hz i))
    (S.existsFinCasesExacts (InlH.lab S hu i) (InlH.lab S hvAux i) (InlH.lab S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at evalBd
  have triA := dist_triangle (S.triA (x' i) (y' i) (z' i)) (S.triA (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 triA).trans evalBd.1) (Nat.cast_nonneg _), div_le_div_of_nonneg_right evalBd.2 (Nat.cast_nonneg _)⟩
variable {S} in
/-- 逐步推得极限的等式。 -/ private theorem tendstoGtTri_2 {x y z : S.filterAux_6} {x' y' z'} (hx : S.InlH x' x) (hy : S.InlH y' y) (hz : S.InlH z' z) :
    Tendsto (fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((InlH.tendstoGtLam hx).1.add (InlH.tendstoGtLam hy).1).add (InlH.tendstoGtLam hz).1
  refine tendstoTendstoGt R.U (C := RMA.radius x + RMA.radius y + RMA.radius z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (RMA.valNN _) (Nat.cast_nonneg _))]
  exact (triLeDist hx hy hz hx hy hz i).2.trans hi
variable {S} in
/-- 以 dist x u + dist y v + dist z w 为上界。 -/ private theorem triLeDist_3 {x y z u v w : S.filterAux_6} {x' y' z' u' v' w'} (hx : S.InlH x' x) (hy : S.InlH y' y)
    (hz : S.InlH z' z) (hu : S.InlH u' u) (hvAux : S.InlH v' v) (hw : S.InlH w' w) :
    (ultralimit R.U fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) -
      (ultralimit R.U fun i => RMA.radius (S.triA (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendstoGtTri_2 hx hy hz).sub (tendstoGtTri_2 hu hvAux hw))
    (((InlH.tendstoGtDist hx hu).add (InlH.tendstoGtDist hy hvAux)).add (InlH.tendstoGtDist hz hw))
    fun i => (triLeDist hx hy hz hu hvAux hw i).1
/-- 由双向不等式得到极限的等式。 -/ theorem tendstoGtTri {x y z : S.X} {x' y' z'} (hx : S.InlH x' x.1) (hy : S.InlH y' y.1) (hz : S.InlH z' z.1) :
    Tendsto (fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.SSImpl x y z)) := by
  have le := triLeDist_3 hx hy hz (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z)
  have ge := triLeDist_3 (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [SSImpl, le_antisymm ge le]
  exact tendstoGtTri_2 hx hy hz
/-- 给出 S.SSImpl x y z - S.SSImpl x' y' z' 的上界。 -/
theorem subLeDist_26 (x y z x' y' z' : S.X) : S.SSImpl x y z - S.SSImpl x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  triLeDist_3 (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep x') (S.inlCondRep y') (S.inlCondRep z')
end IndepH
end APF.Ultralimits
end
end

section -- P.M01460
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}
/-- 限制 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) 的上界。 -/ def HeightGap (R : UFTopUnif) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)
/-- 给出 R.J i * u i * Real.exp (w' i) 的上界。 -/
theorem HeightGap.logBd {w w' : ℕ → ℝ} (h : HeightGap R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hu hJA
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ hJA two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring
/-- 用线性估计证明 w' i + Real.log (R.J i) ≤ w i。 -/ theorem HeightGap.logBound_298 {w w' : ℕ → ℝ} (h : HeightGap R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have hJA := UFTopUnif.tendstoFilter (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := hJA.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.logBd one, hJA] with i hi hJA
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]
omit [DecidableEq σ] in
/-- 改写后证明关于和的断言。 -/ theorem HeightGap.addGtLog (h : HeightGap R (z α) (z γ)) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : R.MesUnif (Z α + coeffEqSupp P • Z γ) (z α) := by
  refine hZImpl.monoOfForall hNeA (h.logBd ?_)
  filter_upwards [hP, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.prLePow hi hJA).2.2.2
/-- 用距离定义 oneA。 -/ def oneA (S : IndepH R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.inlLeDist a z₀) + √(2 * m / k)
/-- 化简后得到极限的等式。 -/ theorem tendstoGtLam7 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => oneA S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendstoGtAtTop_11 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [oneA, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root
/-- 利用外延性证明乘方的比较关系。 -/ theorem finGt_3 (hn : 0 < R.n) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (completionE : HeightGap R (z α) (z γ))
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.FilterH fun P =>
    idealEqLog (S.K Z w) ^ 2 - 6 * oneA S (S.K Z w) (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)) k a *
      idealEqLog (S.K Z w) ≤ S.valLePow3.limTop (.fin P) (S.K (Function.update Z α (Z α + coeffEqSupp P • Z γ)) w) (S.valLePow3.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeA completionE.logBound_298 w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, distLeMul2⟩ := S.distInlCond hn F hZImpl hNeA pos inj hw 0 1 (UFTopUnif.cGt 0)
    (UFTopUnif.cGt 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using hZImpl.addGtLog α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at distLeMul2
  refine ((filterLeFin F hk neg hy₀ (e₀.mono fun _ => And.left)).depGt UFTopUnif.filterCondGtFilter).mono
    fun P ⟨stepBd2, subA⟩ => ?_
  have hP := UFTopUnif.finAux_4 subA
  have size := completionE.addGtLog hZImpl hNeA subA
  obtain ⟨x, y, hy, e, -, -, opTgt⟩ := S.distInlCond hn F hZImpl hNeA pos inj hw (coeffEqSupp P) 1 hP.2.1 (UFTopUnif.cGt 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at opTgt
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.valLePow3.powBoundAux_276 hP (S.valLePow3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeA ⟨_, size⟩) w) ?_ distLeMul2 opTgt
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.shortLipschitzWithLe a _) ?_
  · rw [MetricCone.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.valLePow3.natAbsEqMul _ _ _ _ hP, MetricCone.val3, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (stepBd2 x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring
/-- 化简后得到R.FilterH的等式。 -/ theorem finGt (hn : 0 < R.n) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (completionE : HeightGap R (z α) (z γ)) :
    R.FilterH fun P => S.valLePow3.UpdateCond_3 (.fin P) (coeffEqSupp P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | SubMem (fun j => w (α, j)) fun j => w (γ, j)}
  have rangeUnion := UFTopUnif.FilterH.tailGt count fun w hw => UFTopUnif.FilterH.all fun j : ℕ =>
    finGt_3 (S := S) hn hZImpl hNeA completionE (sub hw) (Nat.le_add_left 2 j) j
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFilter).mono fun P ⟨h, subA⟩ => ?_
  have hP := UFTopUnif.finAux_4 subA
  have size := completionE.addGtLog hZImpl hNeA subA
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  refine S.valLePow3.updateCond_3 hP evalEqZero_3 hNeA ⟨_, size⟩ dense fun w hw => ?_
  refine S.valLePow3.distLeAntisymmEq hP (S.valLePow3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeA ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendstoGtLam7 (S.K Z w) _).const_mul 6).mul_const (idealEqLog (S.K Z w))).const_sub (idealEqLog (S.K Z w) ^ 2)
end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end

section -- P.M62512
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 逐步推得 τ.𝔞 非负。 -/ private theorem valueNonneg_235 (τ : S.valLePow3.CharZeroInj) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.filterGtLog.2 dist_nonneg).trans (τ.hValBd ⟨0, hm⟩)
/-- 化简后得到 τ.bound 非负。 -/ private theorem boundNonneg (τ : S.valLePow3.CharZeroInj) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [LimitGeometry.CharZeroInj.bound, hm]
  · exact mul_nonneg (by positivity) (S.valueNonneg_235 τ hm)
/-- 化简后得到与积有关的存在性结论。 -/ private theorem pairwiseEqValBound (τ : S.valLePow3.CharZeroInj) :
    ∃ (g : ProjVarsAux) (I : Fin τ.m → ℕ → Finset MAI) (n : Fin τ.m → S.MvPolyAevalCond),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.IntegralEqFilterCond (τ.u k) (n k) ∧
        S.mvPEqEval (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ valEqZero7 (τ.u k i), ∀ h ∈ adjLeSm (coordPart (I k i)), (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.existsLinkFin (τ.ok k)
    (fun i => (adjLeSm (coordPart (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n valLePow e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨valLePow k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh
/-- 逐步推得与极限有关的存在性结论。 -/ theorem filterLeBound (τ : S.valLePow3.CharZeroInj) : ∃ ν : ℕ → AGG.CharZeroInj S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧ (∀ (x : S.X) y, S.InlH y x.1 → Tendsto (fun i => S.d.suppLog (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.mvP4 x))) ∧ ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧
      BinFm.IntStep (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ RMA.radius (y i).negShift ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.suppLog (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_, fun y ρ c ε hε hy => ?_⟩
    · simpa [ArakDeg.trivE, LimitGeometry.CharZeroInj.mvP4] using (IntLog.tendstoBound_3 hy.1).1
    · filter_upwards [hy, S.lamPos] with i hi pos
      simp only [ArakDeg.trivE, LimitGeometry.CharZeroInj.bound, hm]
      have := S.d.valNonneg4 hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.pairwiseEqValBound τ
  choose ν detCol mem pts sum using fun i =>
    suppEqSum hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (primeFactorsIff.1 (mem i ℓ h))⟩, fun x y hy => ?_, fun y ρ c ε hε hy => ?_⟩
  · have isRelBind : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.disjointSpan h
    have lim := (IntLog.tendstoBound_3 hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendstoGtLog_11 (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [isRelBind] with i hi
    rw [ArakDeg.suppLog, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.valueNonneg_235 τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.distLeLam2 (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.hValBd k).trans_lt ha)
    filter_upwards [hy, size, S.oneLeLam_3, S.logBound_146 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, hJA, _⟩ err
    have ssAux := S.hA.clsA5 τ.m (fun k => I k i) (g i) (ν i) (detCol i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => pts i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [pts i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1
/-- 给出 -S.D x + τ.mvP4 x 的上界。 -/ theorem ssAux (τ : S.valLePow3.CharZeroInj) (x : S.X) : -S.D x + τ.mvP4 x ≤ τ.bound * idealEqLog x := by
  obtain ⟨ν, -, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨y, hy, least⟩ := S.inlCondEq x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.powBoundAux_359 K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.oneLeLam_3] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.mvP4 x) ≤ τ.bound * (idealEqLog x + ε) + ε := fun ε hε => by
    have norm := S.lamBound_33 hy.tendstoGtLam.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (idealEqLog x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩), S.lamPos] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (idealEqLog x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith
/-- 化简后得到 R.FilterExp2 (coeffEqSupp a)。 -/
private theorem monoLeTrans {a c : ℕ → ℕ} (hc : R.FilterExp2 (coeffEqSupp c)) (h : ∀ i, a i ≤ c i) : R.FilterExp2 (coeffEqSupp a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i
/-- 清除分母后证明极限的比较关系。 -/ theorem mvPolyLeValSubring {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.FilterExp2 (coeffEqSupp c)) : ∀ (τ : S.valLePow3.CharZeroInj) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.isBddGtFm A₀ → z₁ ∈ S.isBddGtFm A₀ → existsEqNegOfNatSmul ∈ S.isBddGtFm A₀ → y ∈ S.isBddGtFm A₁ →
    -S.D y + τ.mvP4 y + S.tendstoGtMvPoly a y z₀ + S.tendstoGtMvPoly b y z₁ + S.tendstoGtMvPoly c y existsEqNegOfNatSmul + S.infLog a c y z₀ ≤
      (valSr.fin c).depth R * (idealEqLog y * (S.SSImpl z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.mvP4 z₀) + (S.D z₁ - τ.mvP4 z₁) + (S.D existsEqNegOfNatSmul - τ.mvP4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ existsEqNegOfNatSmul y isRelBind b₀ b₁ bi hEdivLtOfLtMulEq
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.inlCondEqSupportMonom b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.inlCondEqSupportMonom b₁
  obtain ⟨xiA, relIndexNeZero, condInr, ii⟩ := S.inlCondEqSupportMonom bi
  obtain ⟨w, rw, vAddRingChar, smAux59⟩ := S.inlCondEqSupportMonom hEdivLtOfLtMulEq
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendstoGtMax_2 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendstoGtMax_2 A₁
  have int : ∀ i v, BinFm.IntStep (![x₀ i, x₁ i, xiA i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _), (smAux59 i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.IsFinGenerated (![x₀ i, x₁ i, xiA i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, relIndexNeZero.1.fin i, rw.1.fin i]
  choose h' powLeAck isIntIff hFinIdx3 elimBd4 using fun i =>
    supportMonomLeSupp S.hA.cls4 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 isRelBind] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendstoGtLam_15 hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.lamBound_33 l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.lamBound_33 l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendstoGtMvPoly_2 (monoLeTrans hc fun i => (hac i).2) rw r₀)).add
    (S.tendstoGtMvPoly_2 (monoLeTrans hc hbc) rw r₁)).add (S.tendstoGtMvPoly_2 hc rw relIndexNeZero)).add real
  have right := (hc.filterGtLog.1.mul ((rw.tendstoGtLam.2.1.mul ((S.tendstoGtTri r₀ r₁ relIndexNeZero).add rw.tendstoGtLam.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim existsEqNegOfNatSmul xiA relIndexNeZero))
  rw [e₀, e₁, condInr] at right
  rw [vAddRingChar] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.lamBound_33 total (lt_add_of_pos_right _ hε)
    have ssAux := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.oneLeLam_3, R.powBoundAux_359 (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ hJA
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨powLeAck i, isIntIff i, by linarith, (hFinIdx3 i).trans hi⟩)
    filter_upwards [ssAux, off, range, S.rLeLam_2 (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.oneLeLam_3]
      with i ssAux off range err ⟨hl, hJA, _⟩
    have := elimBd4 i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [triA]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.boundNonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.logLeRk2 (fun i => Real.log (c i)) * (RMA.radius y.1 * (_ + RMA.radius y.1) + _) + _ + _
  linarith
end IndepH
end APF.Ultralimits
end
end

section -- P.M59450
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 选取 Z 使 R.LocMeasureCond_2 Z z。 -/ private theorem existsEmptyElim {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.FilterLogCond (z α)) :
    ∃ Z, R.LocMeasureCond_2 Z z := (UFTopUnif.elimGt_3 (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left
/-- 选取 Z 使 R.LocMeasureCond_2 Z z。 -/ private theorem filterCond_8 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → smVarieties) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.LocMeasureCond_2 Z z → R.FilterH (Q m Z z)) : R.FilterH fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCond (z α)) → ∃ Z, R.LocMeasureCond_2 Z z ∧ Q m Z z P := by
  refine .all fun m => .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxAux fun hz => ?_
  obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
  exact (h m Z z hZImpl).mono fun P hP => ⟨Z, hZImpl, hP⟩
/-- 选取 m 使 R.LocMeasureCond_2 Z₀ (z ∘ e.symm)。 -/
private theorem existsEquivFinCompDef {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → smVarieties) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCond (z α)) → ∃ Z, R.LocMeasureCond_2 Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → smVarieties), R.LocMeasureCond_2 Z₀ (z ∘ e.symm) ∧ R.LocMeasureCond_2 (Z₀ ∘ e) z ∧ Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, dependsOnAux_13, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => hZImpl.2.1 _
  exact ⟨_, e, Z₀, dependsOnAux_13, by simpa [Function.comp_def] using dependsOnAux_13.comp e.toEmbedding, hQ⟩
variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count
/-- 证明R.FilterH的等式。 -/ private theorem filterCondGtFin_4 : R.FilterH fun P => S.valLePow3.RangeValSubringCond (.fin P) 𝔖 := by
  have rangeUnion := filterCond_8 count (Q := fun _ Z _ P => S.valLePow3.RampProfiles (.fin P) (Set.range (S.K Z)))
    fun _ _ _ hZImpl => DivAtTopTendstoConstNhdsTheory.filterCondGtFin_2 (.famAux_2 hZImpl)
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ σ _ Z z hZImpl hz => ?_
  obtain ⟨m, e, Z₀, dependsOnAux_13, dependsOn15, clean⟩ := existsEquivFinCompDef h hZImpl hz
  exact S.valLePow3.rangeAux_48 hP dependsOn15 hZImpl (S.valLePow3.rangeAux_37 (.famAux_2 dependsOnAux_13) e clean)
/-- 证明指数函数的比较关系。 -/ private theorem filterLeExp : R.FilterH fun P => ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.valLePow3.RampProfiles (.fin P) (Set.range (S.valLePow3.K ![Z 0 + Z 1, Z 0])) := by
  have rangeUnion : R.FilterH fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.FilterLogCond (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.LocMeasureCond_2 Z z ∧ S.valLePow3.RampProfiles (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxAux fun hz => .instMaxAux fun completionE => ?_
    obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
    exact (DivAtTopTendstoConstNhdsTheory.filterCondGtFin_2 (LimitGeometry.famAux_22 hZImpl completionE)).mono fun P hP => ⟨Z, hZImpl, hP⟩
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ Z z hZImpl hz completionE => ?_
  obtain ⟨Z₀, dependsOnAux_13, clean⟩ := h z hz hZImpl.2.1 completionE
  exact S.valLePow3.rangeAux_46 hP dependsOnAux_13 hZImpl completionE clean
/-- 分情况证明极限的归属条件。 -/ private theorem filterCondFin (hn : 0 < R.n) : R.FilterH fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    DivAtTopTendstoConstNhdsTheory.HeightGap R w w' → S.valLePow3.MatIsSymmCases (.fin P) 𝔖 w w' := by
  have rangeUnion := filterCond_8 count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → DivAtTopTendstoConstNhdsTheory.HeightGap R (z α) (z γ) →
      S.valLePow3.UpdateCond_3 (.fin P) (coeffEqSupp P) Z α γ)
    fun _ _ _ hZImpl => .all fun _ => .all fun _ => .instMaxAux fun hNeA => .instMaxAux fun completionE => DivAtTopTendstoConstNhdsTheory.finGt hn hZImpl hNeA completionE
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFilter).mono fun P ⟨h, subA⟩ w hw w' hw' completionE σ _ _ Z z α γ a hNeA hZImpl hα hγ sumSm2 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact sumSm2 δ h₁ h₂
  obtain ⟨m, e, Z₀, dependsOnAux_13, dependsOn15, step⟩ := existsEquivFinCompDef h hZImpl hz
  have size := Exists.intro _ (completionE.addGtLog dependsOn15 hNeA subA)
  exact S.valLePow3.updateCond_2 (UFTopUnif.finAux_4 subA) dependsOn15 hZImpl hNeA size (S.valLePow3.updateCond (.famAux_2 dependsOnAux_13) e hNeA
    size (step _ _ (e.injective.ne hNeA) (by simpa using completionE))) a ha
omit count in
/-- 证明 Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) 等条件。 -/ theorem algebE (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → S.valLePow3.ValH 𝔖 P := fun _ count =>
  ((S.filterCondGtFin_4 count).depGt ((S.filterLeExp count).depGt (S.filterCondFin count hn))).jLeRk
end IndepH
end APF.Ultralimits
end
end

section -- P.M84128
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F
variable {L : Type*} [CRL L] {a : ℝ} {k : ℝ≥0} {y u v : L2F L}
/-- 化简后得到 PrimesPmin id。 -/ theorem monotoneE : PrimesPmin id := ⟨monotone_id, 1, fun t => by simp⟩
/-- 利用单调性证明 PrimesPmin (minMax10 a k)。 -/ theorem primesPminMinMax (a : ℝ) (k : ℝ≥0) : PrimesPmin (minMax10 a k) := by
  refine ⟨fun s t h => by unfold minMax10; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (minMaxNonneg t).1]
  exact (minMaxNonneg t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))
/-- 用comp定义 mid。 -/ def mid (a : ℝ) (k : ℝ≥0) (y : L2F L) : L2F L := comp (minMax10 a k) (primesPminMinMax a k) y
/-- 改写后证明 (APF.RMA.box (sumSm2 a k y) (mid a k y)) = y。 -/ theorem midEqY (a : ℝ) (k : ℝ≥0) (y : L2F L) : (APF.RMA.box (sumSm2 a k y) (mid a k y)) = y := by
  rw [sumSm2, mid, addEq_330 _ _ _ _ (maxMinEqE ▸ monotoneE)]
  simpa only [maxMinEqE] using monotoneEqX monotoneE y
/-- 分情况证明和的比较关系。 -/ theorem stepMid (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact IntAemeasurable.stepEqTop4 _ _ fun b => h₀.trans (minMaxNonneg b).1
  · refine IntAemeasurable.step21 _ _ fun b => ?_
    simp only [minMax10, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact IntAemeasurable.stepEqBot4 _ _ fun b => (minMaxNonneg b).2.trans_lt (not_le.1 h₁)
/-- 分情况证明k的比较关系。 -/ theorem stepEqBot_9 (T : L) (c : ℝ) : (k • ofLatEl T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [RMA.valEqZero3, stepEqBot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [stepBd hk, stepEqBot2, div_le_iff₀ pos, zero_mul, one_mul]
/-- 用线性估计证明 (mid a k y).LowS k。 -/ theorem midAux : (mid a k y).LowS k where
  low c hc := by rw [stepMid, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [stepMid, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]
/-- 用线性估计证明 (y.shift c).LowS (r + s)。 -/ theorem natAbsAux_9 {r c s : ℝ} (h : y.LowS r) (hc : |c| ≤ s) : (y.shift c).LowS (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩
/-- 分情况证明距离的比较关系。 -/ theorem distLeStep_2 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • ofLatEl (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have subMemL : PrimesPmin fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jump : k • ofLatEl (y.step j) = comp _ subMemL y := by
    apply L2F.ext; funext c
    rw [stepEqBot_9]
    split_ifs with c₀ c₁
    · exact (IntAemeasurable.stepEqTop4 _ _ fun b => by split_ifs <;> linarith).symm
    · exact (IntAemeasurable.step21 _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (IntAemeasurable.stepEqBot4 _ _ fun b => by split_ifs <;> linarith).symm
  rw [jump, mid, distEqInt, ← ResGeo.DiracFin.realEqStep3 y (by linarith), mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := minMaxNonneg (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [minMax10, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [minMax10, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]
/-- 分情况证明 Step12 y (sumSm2 a k y)。 -/ theorem stepCond_5 : Step12 y (sumSm2 a k y) := fun c => by
  rw [step10]
  split_ifs <;> simp
/-- 证明 Step12 y (u.shift c)。 -/ theorem Step12.natAbsA (h : Step12 y u) (c : ℝ) : Step12 y (u.shift c) := fun _ => h _
/-- 改写后证明 StepCond_4 u v。 -/ theorem Step12.stepCond_7 (h : Step12 y u) (h' : Step12 y v) : StepCond_4 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l
/-- 用线性估计证明 dist u (u.truncate r) ≤ 2 * dist u v。 -/ theorem distBound_41 {r : ℝ≥0} (h : v.LowS r) (u : L2F L) : dist u (u.truncate r) ≤ 2 * dist u v := by
  have short := (lipschitzGtLam r).dist_le_mul u v
  rw [h.lamE2, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.truncate r) v]
end APF.Ultralimits.AMAlg
end
end

section -- P.M26455
noncomputable section
namespace Arithmetic
open NumberField
/-- 给出 (d : ℝ) * (Real.log 2 + L) 的上界。 -/ theorem logLePrimitiveElementConstant (d : ℕ) (X L : ℝ) (hX : 1 ≤ X) (hL : L ≤ 2 * (d + 1) * X) :
    (d : ℝ) * (Real.log 2 + L) ≤ ((primitiveElementConstant d : ℕ) : ℝ) * X := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc : ((primitiveElementConstant d : ℕ) : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold primitiveElementConstant; push_cast; ring
  rw [hc]
  have e1 : (d : ℝ) * (Real.log 2 + L) ≤ (d : ℝ) * (X + 2 * (d + 1) * X) := by
    apply mul_le_mul_of_nonneg_left _ hd; linarith
  have e2 : (d : ℝ) * (X + 2 * (d + 1) * X) = ((d : ℝ) * (1 + 2 * (d + 1))) * X := by ring
  have e3A : (d : ℝ) * (1 + 2 * (d + 1)) ≤ 16 * ((d : ℝ) + 1) ^ 3 := by nlinarith
  have e4 : ((d : ℝ) * (1 + 2 * (d + 1))) * X ≤ 16 * ((d : ℝ) + 1) ^ 3 * X := mul_le_mul_of_nonneg_right e3A (by linarith)
  linarith
/-- 给出 intHt c 的上界。 -/ theorem logBound_616 (c : ℤ) (d : ℕ) (H : ℝ) (hH : 1 ≤ H) (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) :
    intHt c ≤ (d : ℝ) * (Real.log 2 + Real.log H) := by
  unfold intHt
  have hpos : (0 : ℝ) < 2 * H := by linarith
  have hgeAux : (1 : ℝ) ≤ (2 * H) ^ d := one_le_pow₀ (by linarith)
  have hm : max 1 |(c : ℝ)| ≤ (2 * H) ^ d := by
    rw [mul_pow]; apply max_le _ (by linarith)
    linarith [show (1:ℝ) ≤ 2 ^ d * H ^ d from by rw [← mul_pow]; exact hgeAux]
  calc Real.log (max 1 |(c : ℝ)|) ≤ Real.log ((2 * H) ^ d) := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hm
    _ = (d : ℝ) * (Real.log 2 + Real.log H) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
/-- 逐点验证条件 NumFieldFinrankCond_205。 -/ theorem isIntegralRingOfIntegers : NumFieldFinrankCond_205 := by
  intro F _ _ d θ hd hdegAux hH
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have hmapAux : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hMinpolyEq_11 : (minpoly ℤ (θ : F)).natDegree = d := by
    rw [← hdegAux, hmapAux, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
  refine ⟨minpoly ℤ (θ : F), minpoly.monic hint, hMinpolyEq_11, ?_, ?_, ?_⟩
  · rw [RingOfIntegers.minpoly_coe]; exact minpoly.aeval ℤ θ
  · have h1 := linearIndependent_pow (K := ℚ) (θ : F)
    rw [hdegAux] at h1
    have h2 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := (LinearIndependent.iff_fractionRing ℤ ℚ).2 h1
    refine LinearIndependent.of_comp ((algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap) ?_
    convert h2 using 1
    funext a
    simp
  · intro i
    have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
      (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
    rw [hmapAux, Polynomial.coeff_map, hd] at hc
    have hc' : |((minpoly ℤ (θ : F)).coeff i : ℝ)| ≤ (max 1 (house (θ : F))) ^ d * 2 ^ d := by
      have e : ‖(algebraMap ℤ ℚ) ((minpoly ℤ (θ : F)).coeff i)‖ = |((minpoly ℤ (θ : F)).coeff i : ℝ)| := by
        simp [Int.norm_eq_abs]
      rw [e, max_comm] at hc
      refine hc.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.choose_le_two_pow d (d / 2)
    have exp149 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    exact (logBound_616 _ d _ exp149 hc').trans
      (logLePrimitiveElementConstant d (logDiscr_7 F) _ (oneLeLogDiscr F) hH)
end Arithmetic
end
end
