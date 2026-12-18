import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials7

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M69619 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond (submAux_143 submMaxBeta submAux_99 totalDegreeNatDegree submAux_77 submMaxBeta_2 cardAux inlAux_4)
open Arithmetic.HomogSquarefreeCond.AlgA (cardAux_10)
open Arithmetic.HomogSquarefreeCond.AlgA.ArithCondCond_3 (qMemDep xMemMul depBound depMembership_4
  xMemArith finrankBound_10)
/-- 化简后证明inlAux_4恒等式。 -/
private theorem betaEq (q r s l m κ : ℕ) (τ : IhCases r → ℝ) :
    inlAux_4 1 q r s l m κ (τ ∘ elimInl r) 0 =
      (submMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submAux_99 r s l m * τ IhCases.beta := by
  simp only [inlAux_4, Arithmetic.HomogSquarefreeCond.maxBeta, maxBeta, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl
/-- 由线性关系推出该结论。 -/
theorem finrankBoundLeRfl : PrimeLocalResolutionDataCond := by
  intro hIso mulPos_21 mulPos_20 inverseAux_4 hOne q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ hEq34 τ hτ
  obtain ⟨-, hS2, -⟩ := finrankBound_10 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, Pt, A, h1, h2⟩ := hOne hIso mulPos_21 mulPos_20 inverseAux_4 q s l m κ r k hq hr hl hk p
      (ResGeo.PFC p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ hEq34
  have hc : 16 * cardAux_10 q r s l m κ ≤ cardAux 1 q r s l m κ := by unfold cardAux_10; omega
  have hTotalLePow : (4 * cardAux_10 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * cardAux_10 q r s l m κ ≤ k by omega)
  have hN : (2 * cardAux_10 q r s l m κ : ℝ) + submAux_99 r s l m + κ ≤
      ((cardAux 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * cardAux_10 q r s l m κ + submAux_99 r s l m + κ ≤
        cardAux 1 q r s l m κ / 2 by omega)
  have hEvalGtElim : ∀ j, Pt j ∈ submSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, valuationAux_91, hlead⟩ := h2 j
    refine xMemArith (j := 0) (γ := inlAux_4 1 q r s l m κ (τ ∘ elimInl r))
      (qMemDep hd (by linarith)) ?_ fun _ => xMemMul le_sup_left (depBound hTotalLePow) hlead
    rw [betaEq]
    exact valuationAux_91 τ hτ
  have hy : grpOver p (arithAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
        aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) =
      grpOver_2 p (ResGeo.PFC p) r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
        grpOver p (arithAux_2 r m) (ResGeo.PFC p) (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submAux_99 r s l m * Pt j * A j)]
  refine add_mem (xMemMul le_sup_right (depBound (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submAux_99 r s l m * Pt j * A j =
    Pt j * (grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submAux_99 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (hEvalGtElim j))
    (qMemDep (mulDep (powDep (depMembership_4 m IhCases.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open MvPolynomial Arithmetic.AllDegreesForm.FpDual
namespace MvPolyHomogCond_29
/-- 用归纳法证明求值恒等式。 -/
theorem renameEqAeval_4 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]
/-- 由定义得elimInl恒等式。 -/
theorem elimInlEq_3 (r : ℕ) : elimInl r HomogSquarefreeCond.IhCases.polynomialMvPoly_4 = IhCases.polynomialMvPoly_4 := rfl
/-- 由定义得赋值恒等式。 -/
theorem elimInlEq_2 (r : ℕ) : elimInl r HomogSquarefreeCond.IhCases.valuationEqSubring = IhCases.valuationEqSubring := rfl
/-- 由定义得elimInl恒等式。 -/
theorem elimInlEqInlInr_2 (r : ℕ) : elimInl r HomogSquarefreeCond.IhCases.inlInr_9 = IhCases.inlInr_9 := rfl
/-- 由定义得elimInl恒等式。 -/
theorem elimInlEqInlInr (r : ℕ) : elimInl r HomogSquarefreeCond.IhCases.inlInr_12 = IhCases.inlInr_12 := rfl
end MvPolyHomogCond_29
open MvPolyHomogCond_29 in
/-- 逐点验证MvPolyHomogCond_29。 -/
theorem arithAlg_2 : MvPolyHomogCond_29 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    Arithmetic.HomogSquarefreeCond.AlgA.mvPolyTotalDegreeNeg K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => elimInl r y.1) Q₁, rename (fun y => elimInl r y.1) Q₂,
    rename (fun y => elimInl r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : HomogSquarefreeCond.IhCases r × Fin 1 => elimInl r y.1)) hQ
  simp only [Arithmetic.HomogSquarefreeCond.AlgA.mvPolyAux_63, Arithmetic.HomogSquarefreeCond.AlgA.mvPolyAux_157, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, renameEqAeval_4, elimInlEq_3, elimInlEq_2, elimInlEqInlInr_2,
    elimInlEqInlInr] at hR
  have hvAux : (fun i => rename (fun y : HomogSquarefreeCond.IhCases r × Fin 1 => elimInl r y.1)
      (![X (HomogSquarefreeCond.IhCases.polynomialMvPoly_4, 0), X (HomogSquarefreeCond.IhCases.valuationEqSubring, 0)] i)) =
      ![(X IhCases.polynomialMvPoly_4 : MvPolynomial (IhCases r) K), X IhCases.valuationEqSubring] := by
    funext i
    fin_cases i <;> simp [elimInlEq_3, elimInlEq_2]
  rw [hvAux] at hR
  exact hR
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond (submMaxBeta cardAux submMaxBeta_3 submMaxBeta_5 submMaxBeta_2)
open Arithmetic.HomogSquarefreeCond.AlgA (residualPow)
namespace CardPrimeCond_9
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_3 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (IhCases r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : grpOver p (arithAux_2 r m) K f ∈ smDep p (arithAux_2 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupp.2 fun b hb => ?_
  rw [depIffSupp2.1 (grpDep (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_14 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (psIdl K (arithAux_2 r m))}
    {x f : MvPolynomial (IhCases r) K} {n : ℕ} (hx : grpOver p (arithAux_2 r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    grpOver p (arithAux_2 r m) K (x * f) ∈ S * smDep p (arithAux_2 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (grpOverMemSubmDep_3 f hf)
/-- 由totalDegree_mul推出乘积的上界。 -/
theorem totalDegreeLeAdd_2 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)
/-- 由整数约束推出submAux_151恒等式。 -/
theorem finrankBound_10 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submAux_151 q s l m κ 1 = 8 * submMaxBeta_5 q s l m κ ∧ 24 * submMaxBeta_5 q s l m κ ≤
        cardAux 1 q r s l m κ / 2 := by
  refine ⟨by simp [submAux_151, submMaxBeta_3], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold cardAux
  simp only [submMaxBeta_3]
  set T := submMaxBeta_2 q m + HomogSquarefreeCond.submMaxBeta_4 s l m + submMaxBeta q s l m
  set S := submMaxBeta_5 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring
end CardPrimeCond_9
open CardPrimeCond_9 in
/-- 由整数约束推出CardPrimeCond_9。 -/
theorem finrankBoundSubfield : CardPrimeCond_9 := by
  intro arithAllDegreesForm hL0Aux q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := finrankBound_10 q s l m κ r hq hr
  set PFC := ResGeo.PFC p
  set depAux_5 := submMaxBeta q s l m with hAsIdealIffValuation
  set B := submMaxBeta_5 q s l m κ with hB
  set G := submAux_151 q s l m κ 1
  set N := cardAux 1 q r s l m κ / 2
  set c := residualPow p PFC m M
  have hc : c ≠ 0 := (hM.map (residualPow p PFC m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hL0Aux PFC r h δ G c h0 hh hc
  set a := (X IhCases.polynomialMvPoly_4 : MvPolynomial (IhCases r) PFC)
  set u := (C c⁻¹ ^ G : MvPolynomial (IhCases r) PFC) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (depAux_5 + δ) = a ^ depAux_5 * aeval ![a, X IhCases.valuationEqSubring] h * (u * Q₁) + a ^ G *
      (u * a ^ depAux_5 * Q₂) +
      (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * (u * a ^ depAux_5 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ depAux_5) * hE - (a ^ δ * a ^ depAux_5) * hu1
  have hB1 : depAux_5 + κ + 1 ≤ B := by rw [hAsIdealIffValuation, hB, submMaxBeta_5]
  have hk1Aux : 1 ≤ k := by omega
  have hrootsAux_8 : grpOver p (arithAux_2 r m) PFC (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X
      IhCases.valuationEqSubring - C c) ∈
      submAux_76 p PFC r m k (mvPolyWittVector_4 p PFC r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    have e : (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c :
        MvPolynomial (IhCases r) PFC) =
        map (residualPow p PFC m) (mvPolyWittVector_4 p PFC r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, mvPolyWittVector_4, mvPolyAux_33]
    rw [e]
    exact arithAllDegreesForm p PFC r m k _ 4 hk1Aux
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ depAux_5).totalDegree ≤ depAux_5 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (grpOverMemSubmDep_14 ?_ ?_) (grpOverMemSubmDep_14 ?_ ?_)) (grpOverMemSubmDep_14 ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := totalDegreeLeAdd_2 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hrootsAux_8)
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) h3
    omega
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond (submMaxBeta cardAux inlAux_4)
namespace PrimeGrpOverCond_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 取elimInrDep_8为⟨(y, 0), Nat.succ_pos m⟩。 -/
private abbrev elimInrDep_8 (r m : ℕ) (y : IhCases r) : inrE (arithAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
omit [Fact p.Prime] in
/-- 改写后证明幂恒等式。 -/
private theorem grpOverEqMonomial_3 (y : IhCases r) (N : ℕ) :
    grpOver p (arithAux_2 r m) K (X y ^ N) = monomial (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [grpOver, aevalId, arithAux_2, elimInrDep_8, ← pow_mul]
/-- 清分母后证明幂恒等式。 -/
private theorem finsuppEqMul (y : IhCases r) (N : ℕ) (ω : IhCases r → ℝ) :
    idlEqP p ω (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natBd, arithAux_2]
  push_cast
  field_simp
  ring
/-- 改写后证明属于smDep。 -/
private theorem grpOverMembership_2 (y : IhCases r) (N : ℕ) {ω : IhCases r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    grpOver p (arithAux_2 r m) K (X y ^ N) ∈ smDep p (arithAux_2 r m) K ω γ := by
  rw [grpOverEqMonomial_3]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]
  exact h
/-- 由整数约束推出和式的上界。 -/
private theorem addBound_396 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submMaxBeta q s l m + κ ≤ cardAux 1 q r s l m κ := by
  unfold cardAux
  have hr4 : 0 < r ^ 4 := by positivity
  have hst : submMaxBeta q s l m + κ ≤ Arithmetic.HomogSquarefreeCond.submMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [Arithmetic.HomogSquarefreeCond.submMaxBeta_3, Arithmetic.HomogSquarefreeCond.submMaxBeta_5]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hr4
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)
end PrimeGrpOverCond_2
open PrimeGrpOverCond_2 in
/-- 由整数约束推出PrimeGrpOverCond_2。 -/
theorem addBoundOneApply : PrimeGrpOverCond_2 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : submMaxBeta q s l m + δ ≤ submMaxBeta q s l m + κ := by omega
  have hS := addBound_396 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨grpOverMembership_2 _ _ ?_, grpOverMembership_2 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ IhCases.polynomialMvPoly_4 ≤ Arithmetic.HomogSquarefreeCond.maxBeta q r (τ ∘ elimInl r) := le_max_left _ _
    have h0 : 0 ≤ τ IhCases.polynomialMvPoly_4 := hτ _
    have hN' : ((submMaxBeta q s l m + δ : ℕ) : ℝ) ≤ (submMaxBeta q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [inlAux_4, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
/-- 由mulPosUnfold推出PrimeIsUnitCond。 -/
theorem arithAlg : PrimeIsUnitCond :=
  mulPosUnfold Arithmetic.HomogSquarefreeCond.AlgA.supportNonemptyWeightedHomogeneous hRootZeroMem hRootZeroLeOne haveICharP submLinearIndependent finrankBoundLeRfl
      arithAlg_2
    finrankBoundSubfield addBoundOneApply
end Arithmetic.AllDegreesForm.FpDual.AlgA
end

/- P.M75967 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
variable {γ ι : Type}
/-- 化简后证明f.comp恒等式。 -/
theorem derivationEq_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (evalAt c x) = evalAt (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [evalAt]) fun i => by cases i <;> simp [evalAt]
/-- 用归纳法证明AevalCond_2。 -/
theorem mvPolyAeval_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : AevalCond_2 I c) : AevalCond_2 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) :=
      fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]
/-- 改写后证明系数非零。 -/
theorem evalNeZero_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω]
    [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x))
    {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (evalAt (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → psIdl K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* psIdl K fun _ : ι => n := evalAt (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : psIdl K (fun _ : ι => n) →ₐ[K] Polynomial (psIdl K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evalAt]) fun i => ?_
    rcases i with g | l
    · simp [h, evalAt, φ]
    · have hNeA : (⟨(e l, 0), hn⟩ : inrE fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : inrE fun _ : ι => n => w.1.1) h')
      simp only [h, evalAt, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg hNeA)
  have hQ : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)) (W.eval₂ h (v θ)) =
      W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have hNeA : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have htRank : (ev K (fun _ : ι => n) x : psIdl K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (evalAt (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evalAt]) fun i => ?_
      rcases i with g | l
      · simp [h, evalAt, ev]
      · simp only [h, evalAt, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← htRank]
  exact (map_ne_zero_iff _ hx).2 hNeA
/-- 取elimInr_17为⟨(some v.1.1, v.1.2), v.2⟩。 -/
def elimInr_17 {ζ : Type} (n : ℕ) (v : inrE fun _ : ζ => n) : inrE fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩
/-- 化简后证明Function.Injective。 -/
theorem injectiveElimInr_5 {ζ : Type} (n : ℕ) : Function.Injective (elimInr_17 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [elimInr_17, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl
/-- 改写后证明属于smDep。 -/
theorem mvPolyMembership_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 k) :
        MvPolynomial.rename (elimInr_17 n) R ∈ smDep p _ K 1 k := by
  classical
  refine depIffSupp.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (injectiveElimInr_5 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (depIffSupp.1 hR a ha)
  rw [idlEqP, idlEqP, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (injectiveElimInr_5 n)]
  rfl
/-- 改写后证明幂为一。 -/
theorem powEqOne_6 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]
/-- 改写后证明属于smDep。 -/
theorem mvPolyMembership_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n)
    (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : psIdl K fun _ : ζ => n) ^ p ^ (n - 1) ∈ smDep p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : psIdl K fun _ : ζ => n) ∈ smDep p _ K 1
      ((p : ℝ) / (p : ℝ) ^ n) := by
    refine depIffSupp.2 fun a ha => le_of_eq ?_
    rw [depIffSupp2.1 (SuppWt.depMembership_12 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [natBd]
  have := powDep h1 (p ^ (n - 1))
  rwa [powEqOne_6 p hn] at this
/-- 整理多项式得幂恒等式。 -/
theorem powEqSum_2 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (hZImpl : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← hZImpl j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring
/-- 改写后证明系数非零。 -/
theorem expBoundNeZero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (expBd ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (expBd ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (expBd ε i) = _
    rw [expBd, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
        ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
end Arithmetic.V.UniformlyEncardCond
end
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF Arithmetic.V Polynomial NumberField
/-- 分情形证明系数恒等式。 -/
theorem coeffEqAdd {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']
/-- 逐点验证求值为一。 -/
theorem mvPolyEqOne_2 {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : MvPolyAevalCond_6 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, coeffEqAdd]
  have h0 : expBd ε 0 = 1 := by
    rw [expBd, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, expBd ε i.succ = 0 := fun i => by
    simp [expBd, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']
/-- 化简后证明至多为一。 -/
theorem oneBound_9 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i
/-- 改写后证明至多为一。 -/
theorem oneBound_56 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i
end Arithmetic.V.UniformlyEncardCond
end
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open Polynomial
namespace PrimeCharPCond_36
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]
/-- 改写后证明系数恒等式。 -/
theorem powerSeriesEq (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm
/-- 改写后证明所需的θ存在。 -/
theorem evalEqCoeff_3 [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X])
    (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := Arithmetic.VerschiebungFrobeniusExistsEqPow.completeSpace p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), Arithmetic.VerschiebungFrobeniusExistsEqPow.wittVectorIffCoeff_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, resAux_20⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, powerSeriesEq, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [powerSeriesEq, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map];
          exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 resAux_20
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)
end PrimeCharPCond_36
/-- 用外延性验证PrimeCharPCond_36。 -/
theorem wittVectorConstantCoeff : PrimeCharPCond_36 := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have hNatDegreeEq_11 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree,
      hNatDegreeEq_11]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have oneLeExpExp : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine PrimeCharPCond_36.evalEqCoeff_3 W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω))
        (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ hFrameEq_4 using oneLeExpExp
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [hFrameEq_4] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have hInjectiveEqCoeff : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map hInjectiveEqCoeff Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have hMultisetEqNatDegree : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW hMultisetEqNatDegree]
  rw [← heq, Multiset.map_map]
  rfl
end Arithmetic.V.UniformlyEncardCond
end
end
end

/- P.M27457 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.One
namespace CoeCompRingHomApplyNatDegreeHasse
open Polynomial hiding smul_pow
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.PolyBounds
variable {σ : Type}
/-- 要求所需的F存在。 -/
def MvPolyCastRingHomCond_2 (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧
      Arithmetic.V.EffectiveForm.BddDegA s F
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_329 (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y
/-- 改写后证明BddDegA。 -/
theorem arithEffectiveForm_10 {D y g : ℕ} (h : D * y ≤ g) :
    Arithmetic.V.EffectiveForm.BddDegA g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  boundedDegreeMvPoly_4 (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (powBoundAux_329 D y).trans (Nat.pow_le_pow_right (by norm_num) h))
/-- 由hF推出s'。 -/
theorem MvPolyCastRingHomCond_2.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : MvPolyCastRingHomCond_2 D x s q)
    (hs : s ≤ s') :
    MvPolyCastRingHomCond_2 D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, boundedDegree hs hb⟩
/-- 化简后证明MvPolynomial。 -/
theorem mvPolyAux_415 (D x s : ℕ) : MvPolyCastRingHomCond_2 D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, boundedDegreeMvPoly_3 s⟩
/-- 改写后证明该结论。 -/
theorem MvPolyCastRingHomCond_2.totalDeg {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : MvPolyCastRingHomCond_2 D x s q) (y : ℕ) :
    MvPolyCastRingHomCond_2 D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, boundedDegree_3 (arithEffectiveForm_10 le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]
/-- 改写后证明BddDegA。 -/
theorem boundedDegreeCard_6 {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA g (A i j)) (hB : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA h (B i j))
    (i j : Fin n) :
    Arithmetic.V.EffectiveForm.BddDegA (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using boundedDegreeMembership_2 Finset.univ _ fun l _ => boundedDegree_3 (hA i l) (hB l j)
/-- 用归纳法证明BddDegA。 -/
theorem boundedDegreeCard_8 {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA g (A i j)) (m : ℕ) (i j : Fin n) :
    Arithmetic.V.EffectiveForm.BddDegA (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact boundedDegreeMvPoly_4 (by simp)
    · exact boundedDegreeMvPoly_3 _
  | succ m ih =>
    rw [pow_succ]
    exact boundedDegree (le_of_eq (by ring)) (boundedDegreeCard_6 (fun i j => ih i j) hA i j)
/-- 用归纳法证明optionEquivLeft恒等式。 -/
theorem mvPolyEqPoly_2 (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]
/-- 分情形证明BddDegA。 -/
theorem arithEffectiveForm_17 {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA s (A i j)) (k : ℕ) :
    Arithmetic.V.EffectiveForm.BddDegA (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact boundedDegree_6 (boundedDegree (by omega) (boundedDegreeMvPoly _))
        (boundedDegree (by omega) (boundedDegree_5 (boundedDegreeRename (hA i j) _)))
    · rw [zero_add]; exact boundedDegree (by omega) (boundedDegree_5 (boundedDegreeRename (hA i j) _))
  have hdetAux := boundedDegreeCard B hB
  have hmapAux : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, mvPolyEqPoly_2,
          MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, mvPolyEqPoly_2]
  have h := (optionEquivLeftAux hdetAux).2 k
  rw [hmapAux] at h
  simpa using h
/-- 改写后证明系数恒等式。 -/
theorem coeffEq_29 {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]
/-- 分情形证明乘积恒等式。 -/
theorem charpolyEqCard {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R)
    (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]
/-- 分情形证明A.charpoly.coeff。 -/
theorem charpolyCoeff {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (matrixAux_960 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (mvPolyCastRingHom_6 : matrixAux_960.map (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA s (matrixAux_960 i j)) (k : ℕ) :
    MvPolyCastRingHomCond_2 D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((XPowCompNatDegreeHasseDerivLe.charpolyLeN A).trans_lt hk)]
    exact mvPolyAux_415 _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * matrixAux_960.charpoly.coeff k, ?_,
    boundedDegree_3 (arithEffectiveForm_10 (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (arithEffectiveForm_17 matrixAux_960 hs k)⟩
  have h1 := congrArg (fun p => p.coeff k)
      (charpolyEqCard (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [coeffEq_29, coeff_C_mul, Fintype.card_fin] at h1
  rw [← mvPolyCastRingHom_6, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1
/-- 分情形证明derivativeAux。 -/
theorem coeffAux_22 {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i)) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (x + 1) (D + s) ((derivativeAux n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using mvPolyAux_415 (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, boundedDegree_3 (boundedDegreeMvPoly_4 ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, derivativeAux, Polynomial.coeff_smul, coeff_derivative,
      MvPolynomial.smul_eq_C_mul]
    have h1 : ((i : MvPolynomial σ ℚ) + 1) = MvPolynomial.C ((i : ℚ) + 1) := by simp
    rw [h1]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : (Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ) * (((n + 1) * e : ℕ) : ℚ) ^ x =
        (((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1)) := by
      simp only [eq_intCast]
      push_cast
      field_simp
      ring
    calc MvPolynomial.C ((Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ)) *
          (MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ x) * g.coeff (i + 1))
        = MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1))) *
            g.coeff (i + 1) := by rw [← key, map_mul, mul_assoc]
      _ = _ := by simp only [map_mul]; ring
  · rw [Int.natAbs_natCast]
    calc e * (i + 1) ≤ (n + 1) * e := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      _ ≤ 2 ^ ((n + 1) * e) := Nat.lt_two_pow_self.le
/-- 由整数约束推出乘积恒等式。 -/
theorem finsuppEq_25 {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring
/-- 用外延性验证aevalDerivative。 -/
theorem coeffAux_17 {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((aevalDerivative n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := coeffAux_22 hD hg hc
  choose H hH boundedDegree_138 using hh
  choose G hG hBaseMembership using hc
  let ElimZero : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have hCz : ElimZero.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      matrixNatDegree n (derivativeAux n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [ElimZero, matrixNatDegree, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have sizes6 : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA (D + s) (ElimZero i j) := by
    intro i j
    simp only [ElimZero, Matrix.of_apply]
    split_ifs
    · exact boundedDegree_5 (boundedDegree_138 i)
    · exact arithEffectiveForm_10 (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact boundedDegreeMvPoly_3 _
  have hpowA : ∀ m, (ElimZero ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      matrixNatDegree n (derivativeAux n g) ^ m := fun m => by
    rw [Matrix.map_pow, hCz, smul_pow]
  let matrixAux_960 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G
        (m + k)) • ElimZero ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have mvPolyCastRingHom_6 : matrixAux_960.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (matrixNatDegree n (derivativeAux n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [matrixAux_960]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply,
        Matrix.sum_apply,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpmAux := congrFun (congrFun (hpowA m) i) j
    rw [Matrix.map_apply] at hpmAux
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hpmAux, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, finsuppEq_25 hm', pow_add, pow_add,
          pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have hAb : ∀ i j, Arithmetic.V.EffectiveForm.BddDegA
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (matrixAux_960 i j) := by
    intro i j
    simp only [matrixAux_960, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := boundedDegreeMembership_2 (Finset.range (n + 2)) _ fun m hm => boundedDegree (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (boundedDegree_3 (boundedDegree_3 (boundedDegree_3
          (arithEffectiveForm_10 (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (boundedDegreeMvPoly_4 (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_)) (hBaseMembership (m + k)))
        (boundedDegreeCard_8 sizes6 m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := charpolyCoeff _ matrixAux_960 mvPolyCastRingHom_6 hAb i
  simpa [aevalDerivative] using this
/-- 由多项式不等式推出aevalDerivative。 -/
theorem coeffAux_21 {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    MvPolyCastRingHomCond_2 D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D))
        ((aevalDerivative n k g).coeff i) := by
  refine (coeffAux_17 hD hk hg hc hxs i).mono ?_
  have hnDCore : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 +
            n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring
/-- 由多项式不等式推出所需的x'存在。 -/
theorem coeffLeFactorial {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, MvPolyCastRingHomCond_2 D x s (g.coeff i)) →
    ∀ q ∈ rangeCoeff_2 n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      MvPolyCastRingHomCond_2 D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [rangeCoeff_2] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have hMvPolyEval_2 : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
    have hF : 0 < n.factorial := Nat.factorial_pos n
    have hP : 0 < 13 ^ n := by positivity
    rw [Nat.factorial_succ, pow_succ 13 n]
    rcases hq with (⟨i, -, rfl⟩ | hq) | ⟨k, hk, hq⟩
    · refine ⟨x, ?_, (hc i).mono ?_⟩
      · have : 1 ≤ ((n + 1) * n.factorial) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [rangeCoeff_2] at hq
      obtain ⟨x', hx', h'⟩ := coeffLeFactorial hD0 n (x + 1) (D + s) (derivativeAux n g) hMvPolyEval_2
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (coeffAux_22 hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by
          nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have hnDCore : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := coeffLeFactorial hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (aevalDerivative n k g) hMvPolyEval_2
            (XPowCompNatDegreeHasseDerivLe.charpolyLeN _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (coeffAux_21 hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring
end CoeCompRingHomApplyNatDegreeHasse
end Arithmetic.One
end
end
end

/- P.M69979 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF Arithmetic.V Polynomial
namespace HasseDerivOneHasseDerivMap
section Algebra
variable {S : Type} [CommRing S]
/-- 由mul_left_cancel推出乘积恒等式。 -/
theorem mulEq_623 {d w b t β coeffEqSign : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * coeffEqSign) : d * β = coeffEqSign :=
  hD.mul_left_cancel (by linear_combination d * h)
/-- 改写后证明乘积恒等式。 -/
theorem mulEqPow_37 {d w b t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z =
        c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
        (d * b * t * c * P * u ^ j) * hK)
/-- 改写后证明系数恒等式。 -/
theorem mulEqPow_39 {d w b' coeffEqSign t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * coeffEqSign) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * coeffEqSign) * t * Z = d * w ^ (K - j) * b' * t * c * P) : coeffEqSign * Z =
        c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination coeffEqSign * h - (d * b' * coeffEqSign * t * c * P * w ^ (K - j)) * hq +
        (d * b' * coeffEqSign * t * c * P * u ^ j) * hK)
/-- 改写后证明幂恒等式。 -/
theorem zEqPow_2 {d w b t u Z g : S} {K e : ℕ} (hELeK : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w hELeK
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)
/-- 改写后证明幂为一。 -/
theorem powEqOne_20 {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)
/-- 由整数约束推出幂恒等式。 -/
theorem powEq_338 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring
/-- 改写后证明幂恒等式。 -/
theorem powEq_318 {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq
/-- 改写后证明和式恒等式。 -/
theorem rangeEq_92 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1),
        a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2
/-- 化简后证明求值恒等式。 -/
theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) =
        MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ
end Algebra
/-- 由MvPolynomial.rename构造mvPId12。 -/
def mvPId12 (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom
variable {γ σ ν : Type}
/-- 由a.eval₂构造mvPolyAux_212。 -/
def mvPolyAux_212 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (mvPId12 γ σ ν) (MvPolynomial.X (.inr (.inr none)))
/-- 化简后证明evalAt恒等式。 -/
theorem derivationEq_64 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (evalAt c x).comp (mvPId12 γ σ ν) = evalAt c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [evalAt, mvPId12])
    (fun i => by rcases i with g | l <;> simp [evalAt, mvPId12])
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEq_65 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    evalAt c x (mvPolyAux_212 a) = (a.map (evalAt c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvPolyAux_212, hom_eval₂, derivationEq_64, eval_map]
  congr 1
  simp [evalAt]
/-- 由eval₂_C推出evalOver恒等式。 -/
theorem evalDerivationEqDerivation_2 {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    evalOver c x 0 (C a) = evalAt c x a :=
  eval₂_C _ _
variable {ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
/-- 由mvPolyAux_212构造mvPolyAux_106。 -/
def mvPolyAux_106 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvPolyAux_212 (derivative 𝒜.W)
/-- 取eeA为𝒜.W.natDegree + M + 1。 -/
def eeA : ℕ := 𝒜.W.natDegree + M + 1
/-- 用幂运算定义mvPolyAux_218。 -/
def mvPolyAux_218 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvPolyAux_212 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvPolyAux_212 𝒜.W ^ (𝒜.W.natDegree - j - 1)
/-- 逐点定义mvPolyAux_226。 -/
def mvPolyAux_226 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * X) τ
/-- 以求和定义mvPolyAux_213。 -/
def mvPolyAux_213 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvPolyAux_226 𝒜 τ).natDegree + 1),
    (mvPolyAux_226 𝒜 τ).coeff k * (mvPolyAux_106 𝒜 ^ 𝒜.W.natDegree) ^ ((mvPolyAux_226 𝒜 τ).natDegree - k)
/-- 逐点验证幂恒等式。 -/
theorem derivationEqMvPoly_4 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * evalAt c x (mvPolyAux_106 𝒜) = 1) :
    evalAt c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => evalAt c x
          (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * evalAt c x (mvPolyAux_106 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  have h1 := mvP7 (eval₂RingHom (evalAt c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc evalAt c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((mvPolyAux_226 𝒜 τ).natDegree + 1),
          evalAt c x ((mvPolyAux_226 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [mvPolyAux_213, map_sum]
        simp only [map_mul, map_pow]
        exact rangeEq_92 _ _ _ _ hs
    _ = (mvPolyAux_226 𝒜 τ).eval₂ (evalAt c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [mvPolyAux_226, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]
variable [Fintype φ]
/-- 以乘积定义mvPolyAux_285。 -/
def mvPolyAux_285 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvPolyAux_212 (𝒜.β f)
/-- 用幂运算定义valuationEqSubring。 -/
def valuationEqSubring : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ
/-- 定义ackBd的取值规则。 -/
def ackBd (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - (𝒜.W.natDegree - j)) * mvPolyAux_285 𝒜 *
                mvPolyAux_213 𝒜 τ *
      mvPolyAux_218 𝒜 j
  | .inr (.inl (some i, j)) => mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - j) * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ *
      mvPolyAux_212 (hasseDeriv j (𝒜.z f i)) * (-mvPolyAux_212 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvPolyAux_212 (𝒜.β g)) * mvPolyAux_213 𝒜 τ *
      mvPolyAux_212 (hasseDeriv j (𝒜.β f)) * (-mvPolyAux_212 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 *
      (mvPolyAux_106 𝒜 ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree
/-- 用幂运算定义algMap。 -/
def algMap : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := valuationEqSubring 𝒜 M τ
  W := X
  z f w := C (ackBd 𝒜 M τ f w)
  β f := C (mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ * mvPolyAux_212 (𝒜.β f))
  monic := monic_X
/-- 逐点验证ElimInrH。 -/
theorem valuesDsimp : ElimInrH 𝒜 M τ (algMap 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (evalAt c x (valuationEqSubring 𝒜 M τ)) := hD
    simp only [valuationEqSubring, map_mul, map_pow] at hD'
    have hIsUnitOfMulIsUnitLeftEq := isUnit_of_mul_isUnit_left hD'
    have hDistBound_9 := isUnit_of_mul_isUnit_left hIsUnitOfMulIsUnitLeftEq
    have hb := isUnit_of_mul_isUnit_right hIsUnitOfMulIsUnitLeftEq
    have hd := isUnit_of_mul_isUnit_left hDistBound_9
    have hw := (isUnit_pow_iff (by unfold eeA; omega : eeA 𝒜 M ≠ 0)).mp
        (isUnit_of_mul_isUnit_right hDistBound_9)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have htRank : ∀ a, (a.map (evalAt c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        evalAt c x (mvPolyAux_212 a) :=
      fun a => (derivationEq_65 c x a).symm
    have hχ : ∀ q, evalAt c (x ∘ Sum.map id some) q = evalAt c x (mvPId12 γ σ ν q) :=
      fun q => (RingHom.congr_fun (derivationEq_64 c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, htRank]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (evalAt c x (mvPolyAux_212 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => mvPolyAux_212 (𝒜.β g))
          (Finset.mem_univ f))) hb
    refine ⟨by rw [htRank]; exact hbf, fun β hβ => ?_, fun Z hZImpl => ?_⟩
    · have h : evalAt c x (valuationEqSubring 𝒜 M τ) * β =
          evalOver c x 0 (C (mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ * mvPolyAux_212 (𝒜.β f))) := hβ
      rw [evalDerivationEqDerivation_2] at h
      simp only [valuationEqSubring, map_mul, map_pow] at h
      rw [hχ, htRank]
      exact mulEq_623 hD' h
    have h : ∀ w, evalAt c x (valuationEqSubring 𝒜 M τ) * Z w = evalAt c x (ackBd 𝒜 M τ f w) := fun w => by
      have h' : evalAt c x (valuationEqSubring 𝒜 M τ) * Z w = evalOver c x 0 (C (ackBd 𝒜 M τ f w)) := hZImpl w
      rwa [evalDerivationEqDerivation_2] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = evalAt c x (mvPolyAux_218 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [ackBd, valuationEqSubring, map_mul, map_pow] at hj
      exact zEqPow_2 (by unfold eeA; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have hAddLeN := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, htRank, mvPolyAux_218, map_mul, map_pow, map_neg, map_one]
      exact powEq_338 (by omega)
    · have hJLeM := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, htRank, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_37 (by unfold eeA; omega) hD' hu hj
    · have hJLeM := j.isLt
      have hsplit : evalAt c x (mvPolyAux_285 𝒜) =
          evalAt c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvPolyAux_212 (𝒜.β g)) *
            evalAt c x (mvPolyAux_212 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [mvPolyAux_285, ← Finset.prod_erase_mul Finset.univ (fun g => mvPolyAux_212 (𝒜.β g))
            (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have hD2Core := hD'
      rw [hsplit] at hD2Core
      simp only [hasseDeriv_map, htRank]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_39 (by unfold eeA; omega) hD2Core hu hj
    · have hj := h (.inr (.inr ()))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          evalAt c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree := by
        rw [derivationEqMvPoly_4 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have hAddLeN := j.isLt
        rw [hY j, map_mul, map_pow]
        exact powEq_318 hu (by omega)
      rw [hτ]
      exact powEqOne_20 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show evalAt c x (valuationEqSubring 𝒜 M τ) ≠ 0
    have hw : evalAt c x (mvPolyAux_106 𝒜) ≠ 0 := by
      rw [mvPolyAux_106, derivationEq_65, ← derivative_map]
      exact hW'
    have hAlgebraMapCoeff : evalAt c x (mvPolyAux_212 𝒜.W) = 0 := by
      rw [derivationEq_65]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * evalAt c x (mvPolyAux_106 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have hd1Core : mvPolyAux_212 (derivative 𝒜.W) = mvPolyAux_106 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, evalAt c x
        (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hAddLeN := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * evalAt c x (mvPolyAux_106 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [mvPolyAux_218, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, hd1Core, map_mul,
            map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(evalAt c x (mvPolyAux_106 𝒜) * evalAt c x (mvPolyAux_106 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvPolyAux_218, map_mul, map_pow, hAlgebraMapCoeff, zero_pow h1, mul_zero, zero_mul]
    have ht : evalAt c x (mvPolyAux_213 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := derivationEqMvPoly_4 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => evalAt c x (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : evalAt c x (mvPolyAux_285 𝒜) ≠ 0 := by
      rw [mvPolyAux_285, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [derivationEq_65]; exact hβ f
    have hd : evalAt c x (mvPId12 γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, derivationEq_64]
      exact hD0
    simp only [valuationEqSubring, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht
end HasseDerivOneHasseDerivMap
end Arithmetic.V.UniformlyEncardCond
end
end
end

/- P.M23085 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCore
open Arithmetic.submoduleMatrix.Core (BinGauss)
namespace FiltrationWeight
section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
end Tower
section Weight
variable (p : ℕ)
/-- 逐点定义depAux_2。 -/
def depAux_2 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : ℤ :=
  Finsupp.weight (fun v : inrE dep => (p : ℤ) ^ v.1.2) a
/-- 由map_add推出和式恒等式。 -/
theorem depEq_37 {ι : Type} {dep : ι → ℕ} (a b : ProjH dep) :
    depAux_2 p (a + b) = depAux_2 p a + depAux_2 p b := map_add _ _ _
/-- 由map_zero推出depAux_2为零。 -/
theorem depEqZero_6 {ι : Type} {dep : ι → ℕ} : depAux_2 p (0 : ProjH dep) = 0 := map_zero _
variable [Fact p.Prime]
/-- 清分母后证明幂恒等式。 -/
theorem powEqFinsupp {ι : Type} (n : ℕ) (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a * (p : ℝ) ^ n = p * (depAux_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, natBd]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring
/-- 由整数约束推出idlEqP的上界。 -/
theorem finsuppIff {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjH fun _ : ι => n) (k : ℝ) :
    idlEqP p 1 a ≤ k ↔ (depAux_2 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := powEqFinsupp p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (depAux_2 p a : ℝ) = idlEqP p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩
/-- 改写后证明属于smDep。 -/
theorem depMemSubmDep_3 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : psIdl K dep) ∈ smDep p dep K 1 0 := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight
section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)
/-- 逐点定义addSubgroupAux_28。 -/
def addSubgroupAux_28 (x : ℤ) : AddSubgroup (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) := {
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ smDep p _ K 1 (N * idlEqP p 1 J) ∧
    (x < depAux_2 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩, add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero] }
variable {p n N}
/-- 改写后证明属于addSubgroupAux_28。 -/
theorem addSubgroupMembership_9 {h : psIdl K fun _ : Φ => n} (hh : h ∈ smDep p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJA
  · rw [coeff_C]
    split_ifs with ha
    · subst hJA ha
      refine ⟨by simpa [idlEqP] using hh, fun h => ?_⟩
      rw [depEqZero_6] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩
/-- 改写后证明属于addSubgroupAux_28。 -/
theorem mvPolyMemAddSubgroup {P : psIdl (psIdl K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) :
    (MvPolynomial.map C P : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [depEqZero_6]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩
/-- 改写后证明属于addSubgroupAux_28。 -/
theorem addSubgroupMembership_5 (v : inrE fun _ : ι => n) :
    (C (X v) : psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ addSubgroupAux_28 p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [idlEqP] using depMemSubmDep_3 p (1 : K),
        fun h => absurd h (by subst ha; simp [depAux_2, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩
variable (p n N) in
/-- 逐点定义addSubgroupLeRfl。 -/
def addSubgroupLeRfl : WVD.MulSubgroups (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := addSubgroupAux_28 p n N
  one := by simpa using addSubgroupMembership_9 (ι := ι) (κ := κ) (N := N) (depMemSubmDep_3 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hJA := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mulDep (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← mLeAdd, hJA] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, depEq_37] at h
      rcases lt_or_ge x (depAux_2 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]
/-- 由hxy推出Monotone。 -/
theorem monotoneAux_15 : Monotone (addSubgroupLeRfl (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩
/-- 改写后证明属于addSubgroupLeRfl。 -/
theorem algebraMapMembership_8 (c : K) :
    algebraMap K (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (addSubgroupLeRfl p n N).F 0 := by
  have : algebraMap K (psIdl (psIdl (psIdl K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact addSubgroupMembership_9 (depMemSubmDep_3 p c) le_rfl
/-- 用归纳法证明属于Ψ.F。 -/
theorem powMembership_3 {S : Type} [CommRing S] (Ψ : WVD.MulSubgroups S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration
section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
  (κ : FrameTopSideSideData Φ B s) (n : ℕ)
end Universal
section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
end Clear
end FiltrationWeight
end Arithmetic.V.TaylorExpansionCore
end
end
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCore
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
namespace ModelIdealCond_3
open FiltrationWeight
section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
/-- 逐点验证IsPointAux。 -/
theorem isPointGt {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPointAux 𝓜 c T Θ v) :
    IsPointAux 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, evalAt (fun g => f (c g)) (fun i => f (T i)) P = f (evalAt c T P) := fun P => by
    rw [evalAt, evalAt, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalOver (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalOver c T Θ a) :=
      fun a => by
    rw [evalOver, evalOver, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩
/-- 改写后证明AevalCond_2。 -/
theorem wittVectorGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : AevalCond_2 I c) : AevalCond_2 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _
end Main
section Trunc
variable (p : ℕ) [Fact p.Prime]
/-- 改写后证明ev恒等式。 -/
theorem depEqMvPoly {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : psIdl K dep) :
    ev K dep (aevalId p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalId p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepVec.aevalIdEqZero (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q
/-- 由sfE推出ev恒等式。 -/
theorem depEq_5 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S)
    (Q : psIdl K dep) : ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (sfE (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm
variable (S : Type) [CommRing S] (s n t : ℕ)
/-- 逐点定义idealAux_13。 -/
def idealAux_13 : Ideal (psIdl S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ idlEqP p 1 J})
/-- 逐点定义IdealCarrier。 -/
abbrev IdealCarrier : Type := psIdl S (fun _ : Fin s => n) ⧸ idealAux_13 p S s n t
/-- 由Pt.map构造idealCarrier。 -/
def idealCarrier : Pt p (Fin s) (IdealCarrier p S s n t) := Pt.map (Ideal.Quotient.mk _) (aevalId p _ S)
/-- 由WittVector.map构造wittVectorIdealCarrier。 -/
def wittVectorIdealCarrier : WittVector p S →+* WittVector p (IdealCarrier p S s n t) :=
  WittVector.map (algebraMap S _)
variable {p S s n t}
/-- 改写后证明ev恒等式。 -/
theorem idealCarrierEqIdeal {K : Type} [CommRing K] [Algebra K S] (Q : psIdl K fun _ : Fin s => n) :
    ev K _ (idealCarrier p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← depEqMvPoly p]
  exact (sfE (Ideal.Quotient.mkₐ K (idealAux_13 p S s n t)) (aevalId p _ S) Q).symm
/-- 由定义得Ideal.Quotient.mk恒等式。 -/
theorem idealEqAlgebraMap (x : S) : Ideal.Quotient.mk (idealAux_13 p S s n t) (C x) =
    algebraMap S (IdealCarrier p S s n t) x := rfl
/-- 用反证法证明系数恒等式。 -/
theorem coeffEq_18 {P P' : psIdl S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealAux_13 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : ProjH fun _ : Fin s => n}
    (hJA : idlEqP p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealAux_13, mem_ideal_span_monomial_image] at h
  by_contra hNeA
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNeA)
  have : idlEqP p 1 J' ≤ idlEqP p 1 J := by
    rw [← add_tsub_cancel_of_le hle, mLeAdd]
    exact le_add_of_nonneg_right (degNonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ idlEqP p 1 J' := hJ'
  linarith
end Trunc
section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : FrameTopSideSideData Φ B s)
/-- 逐点定义wittVectorEval_2。 -/
def wittVectorEval_2 {A : Type} [CommRing A] [Algebra K A]
    (ρ : Pt p Φ (psIdl (psIdl K fun _ : Φ => n) fun _ : Fin s => n))
    (w : Pt p Φ A) (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : inrE (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)
end Main
end ModelIdealCond_3
end Arithmetic.V.TaylorExpansionCore
end
end
end

/- P.M78840 -/
/- 估计本原元与范数形式所需的参数。 -/
section
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore.Affine
open APF.PPM.WCP MvPolynomial Arithmetic.V.TaylorExpansionCore.ToAlgHomApplyCoeToAlgHom
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}
variable (p K s n) in
/-- 逐点定义elimAevalEq。 -/
def elimAevalEq : Pt p (Option (Fin s)) (MatCoeffCarrier K n (Fin s)) := fun o => o.elim 1 (aevalId p _ K)
variable (K s n) in
/-- 逐点定义该量。 -/
abbrev ArithTaylorExpansionCarrier : Type := psIdl (MatCoeffCarrier K n (Fin s)) fun _ : Option (Fin s) => n
variable (p K s n) in
/-- 逐点定义depAux_76。 -/
abbrev depAux_76 : WVD.MulSubgroups (ArithTaylorExpansionCarrier K s n) := WVD.mvP14 _ fun v => -depAux_2 p v
variable (p K s n) in
/-- 按条件分段定义mvPolyDep_3。 -/
abbrev mvPolyDep_3 : WVD.MulSubgroups (ArithTaylorExpansionCarrier K s n) :=
  mvPolyAux_29 K (depAux_2 p) fun v : inrE (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else depAux_2 p v
variable (K s) in
/-- 逐点定义pNeTotalDegree。 -/
def pNeTotalDegree : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X
/-- 化简后证明Finsupp.weight恒等式。 -/
theorem finsuppEq_90 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    Finsupp.weight (fun v => -depAux_2 p v) a = -Finsupp.weight (depAux_2 p) a := by
  have h := finsuppEq_19 (-1) (depAux_2 p) a
  simp only [neg_one_mul] at h
  exact h
/-- 由线性关系推出属于depAux_76。 -/
theorem fMemDep_2 (f : ArithTaylorExpansionCarrier K s n) : f ∈ (depAux_76 p K s n).F 0 := by
  refine WVD.mvPIffSupp.2 fun a _ => ?_
  rw [finsuppEq_90]
  linarith [finsuppNonneg (p := p) a]
/-- 由线性关系推出Finsupp.weight的上界。 -/
theorem finsuppBound_13 {f : ArithTaylorExpansionCarrier K s n} {x : ℤ} (hf : f ∈ (depAux_76 p K s n).F x)
    {a : ProjH fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤
        Finsupp.weight (depAux_2 p) a := by
  have h1 := WVD.mvPIffSupp.1 hf a ha
  rw [finsuppEq_90] at h1
  linarith
/-- 改写后证明属于depAux_76。 -/
theorem algebraMapMemDep_3 (c : K) :
    algebraMap K (ArithTaylorExpansionCarrier K s n) c ∈ (depAux_76 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WVD.mvPMem _ _
/-- 改写后证明属于mvPolyDep_3。 -/
theorem algebraMapMembership_26 (c : K) : algebraMap K (ArithTaylorExpansionCarrier K s n) c ∈ (mvPolyDep_3 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact mvPolyMembership_4 (WVD.mvPMem _ _)
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depGt_6 (o : Option (Fin s)) (m : ℕ) :
    WVD.AnalyticAtH (depAux_76 p K s n) (-1) m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) o) :=
  univGt _ o m fun v _ => by
    rw [neg_one_mul]
    exact WVD.mvPMem2 _ v
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEqGt_5 (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) none) :=
  univGt _ none m fun v hvAux => by
    have h := mvPolyMembership_3 (K := K) (wz := depAux_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : inrE (fun _ : Option (Fin s) => n) => if v.1.1 =
          none then 0 else depAux_2 p v) v
    simp only [hvAux, if_true] at h
    rw [zero_mul]
    exact h
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEqGt_8 (l : Fin s) (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) (some l)) :=
  univGt _ (some l) m fun v hvAux => by
    have h := mvPolyMembership_3 (K := K) (wz := depAux_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : inrE (fun _ : Option (Fin s) => n) => if v.1.1 =
          none then 0 else depAux_2 p v) v
    simp only [hvAux, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depWittVector_4 (w : WittVector p (MatCoeffCarrier K n (Fin s))) (m : ℕ) :
    WVD.AnalyticAtH (depAux_76 p K s n) 0 m (WittVector.map (C : MatCoeffCarrier K n (Fin s) →+* ArithTaylorExpansionCarrier K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _
/-- 分情形证明WVD.AnalyticAtH。 -/
theorem wittVectorGt_9 (l : Fin s) (m : ℕ) :
    WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 m
      (WittVector.map (C : MatCoeffCarrier K n (Fin s) →+* ArithTaylorExpansionCarrier K s n)
          (aevalId p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine mvPolyMembership_4 ?_
  by_cases hj : j < n
  · have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
    rw [hc]
    exact WVD.mvPMem2 (depAux_2 p) _
  · have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [aevalId, hj]
    rw [hc]
    exact zero_mem _
/-- 改写后证明属于smDep。 -/
theorem submDepMembership_5 (hn : 0 < n) {A : MatCoeffCarrier K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ smDep p _ K 1 c) :
    ev K _ (elimAevalEq p K s n) A ∈ smDep p _ K 1 c := by
  refine fMemSubmDep hn ?_ le_rfl
  unfold ev
  refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _) (fun a => ?_) (depAux_2 p) _ _ A (fun v _ => ?_)
    fun a ha => finsuppLePow hn (depIffSupp.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (MatCoeffCarrier K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WVD.monotoneMvP _ (by simp [depAux_2]) (WVD.mvP14 K (depAux_2 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (aevalId p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
      rw [hc]
      exact WVD.mvPMem2 (depAux_2 p) _
/-- 改写后证明ev恒等式。 -/
theorem grpOverEq_9 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (elimAevalEq p K s n) (grpOver p (fun _ : Option (Fin s) => n) K f) =
      grpOver p (fun _ : Fin s => n) K (pNeTotalDegree K s f) := by
  have h : (ev K _ (elimAevalEq p K s n)).comp (grpOver p (fun _ : Option (Fin s) => n) K) =
      (grpOver p (fun _ : Fin s => n) K).comp (pNeTotalDegree K s) := by
    refine algHom_ext fun o => ?_
    have hvAux : (aevalId p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (APF.PPM.WCP.FinsuppWt.numEqOne (fun _ => hn) o) := by
      rw [← APF.PPM.WCP.FinsuppWt.aevalIdEqZero (p := p) (A := K) (APF.PPM.WCP.FinsuppWt.numEqOne (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, grpOver, aeval_X, map_pow, hvAux, depEqCoeff]
    cases o with
    | none => simp [APF.PPM.WCP.FinsuppWt.numEqOne, elimAevalEq, pNeTotalDegree]
    | some l => simp [APF.PPM.WCP.FinsuppWt.numEqOne, elimAevalEq, pNeTotalDegree, grpOver]
  exact DFunLike.congr_fun h f
/-- 改写后证明pNeTotalDegree恒等式。 -/
theorem polynomialEq_90 (f : MvPolynomial (Option (Fin s)) K) :
    pNeTotalDegree K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : pNeTotalDegree K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K)
      (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [pNeTotalDegree, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl
/-- 改写后证明系数恒等式。 -/
theorem coeffEqOptionEquivLeft_2 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (pNeTotalDegree K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support,
        f.coeff (m.optionElim i) := by
  rw [polynomialEq_90, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEq_48 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]
/-- 用反证法证明pNeTotalDegree非零。 -/
theorem aevalNeZero_7 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ)
    (h0 : f ≠ 0) :
    pNeTotalDegree K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (pNeTotalDegree K s f).coeff a.some = 0 := by simp [hz]
  rw [coeffEqOptionEquivLeft_2] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra hNeA
    have h1 := hf hNeA
    have h2 := hf ha
    rw [← hae, finsuppEq_48] at h2
    rw [finsuppEq_48] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp
/-- 由整数约束推出pNeTotalDegree的上界。 -/
theorem totalDegreeBound_7 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) :
    (pNeTotalDegree K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [coeffEqOptionEquivLeft_2] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [finsuppEq_48] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega
/-- 用反证法证明所需的t存在。 -/
theorem finsuppBound_4 {k N : ℕ} (hN : 0 < N) {Q : MatCoeffCarrier K n (Fin s)}
    {Qs : MatCoeffCarrier K n (Option (Fin s))}
    (hclAux : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : ProjH fun _ : Option (Fin s) => n) (hI : Finsupp.weight (depAux_2 p) I < N) :
    ∃ (t : Finset (ProjH fun _ : Fin s => n)) (c : (ProjH fun _ : Fin s => n) → MatCoeffCarrier K n (Fin s)),
      ev K _ (elimAevalEq p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (depAux_2 p) J ≤ Finsupp.weight (depAux_2 p) I ∧
        c J ∈ (WVD.mvP14 K (depAux_2 p)).F (Finsupp.weight (depAux_2 p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), e = aevalId p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Pt p (Fin s) (ArithTaylorExpansionCarrier K s n), z = Pt.map C (aevalId p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (ArithTaylorExpansionCarrier K s n), u = ∑ i ∈ Finset.range (M + 1),
      (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (ArithTaylorExpansionCarrier K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Pt p (Fin s) (ArithTaylorExpansionCarrier K s n), y = fun j => (z j + e (some j)) * u :=
      ⟨_, rfl⟩
  obtain ⟨pt, hptAux⟩ : ∃ pt : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), pt = fun o => o.elim 1 y * x :=
      ⟨_, rfl⟩
  have m1 : Monotone (depAux_76 p K s n).F := WVD.monotoneMvP _
  have he1 : ∀ o, WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact depGt_6 o _
  have hz0Aux : ∀ j, WVD.AnalyticAtH (depAux_76 p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact depWittVector_4 _ _
  have hSubEqBy_2 : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact aevalEqGt_5 _
  have hSubEq_4 : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact aevalEqGt_8 j _
  have hzJ : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact wittVectorGt_9 j _
  have hu1 : WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WVD.AnalyticAtH.mprA fun i _ => WVD.AnalyticAtH.mono m1 ((he1 none).exAlgClos.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WVD.AnalyticAtH (depAux_76 p K s n) 0 (n - 1) u := by
    have h := (WVD.AnalyticAtH.ackMem (Φ := depAux_76 p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (ArithTaylorExpansionCarrier K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have huJ : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WVD.AnalyticAtH.mprA fun i _ => (hSubEqBy_2.exAlgClos.pow i).ofeqA (mul_zero _)
  have hxJ : WVD.AnalyticAtH (mvPolyDep_3 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WVD.AnalyticAtH.ackMem (Φ := mvPolyDep_3 p K s n) (m := n - 1)).add hSubEqBy_2
  have hOneBound_22 : ∀ j, WVD.AnalyticAtH (depAux_76 p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hz0Aux j).mul hu1).ofeqA (by norm_num)).add (((he1 (some j)).mul hu0).ofeqA (by norm_num))
  have hSubEq_10 : ∀ j, WVD.AnalyticAtH (mvPolyDep_3 p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (hSubEq_4 j)).mul huJ).ofeqA (add_zero _)).add (hzJ j).exAlgClos
  have hgeom : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : Pt p (Option (Fin s)) (ArithTaylorExpansionCarrier K s n), d =
      Pt.map C (elimAevalEq p K s n) + e - pt :=
    ⟨_, rfl⟩
  have isIntegralAux_188 : ∀ o, WVD.AnalyticAtH (depAux_76 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hptAux, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, Pt.map,
            elimAevalEq, map_one]
        ring
      rw [h0]
      exact WVD.AnalyticAtH.aevalIff
    | some j =>
      have hzjCore : Pt.map C (elimAevalEq p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hptAux, Pi.sub_apply, Pi.add_apply, Option.elim_some, hzjCore, hy]
        linear_combination (-(z j + e (some j))) * hgeom
      rw [h0]
      exact (((hz0Aux j).add ((he1 (some j)).mono m1 (by norm_num))).mul
          ((he1 none).exAlgClos.pow (M + 1))).ofeqA
        (by push_cast; ring)
  have h1 : ev K _ (elimAevalEq p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = Pt.map C (elimAevalEq p K s n) + e := by rw [hd]; abel
    rw [hs, he, dep17]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (isRelBind p _ K Qs).support ⊆ insert 0 (isRelBind p _ K Qs).support := Finset.subset_insert _ _
    have h10Aux : ev K _ d (monomial (0 : ProjH fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [eval10 pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _),
        MvPolynomial.coeff_add, depEqOne,
      Module.End.one_apply, h10Aux, mul_one]
    have hmem : (∑ J ∈ (insert 0 (isRelBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (depAux_76 p K s n).F
            (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hJA => ?_
      have hm := depMemFinsupp (depAux_76 p K s n) m1 algebraMapMemDep_3 isIntegralAux_188 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (depAux_2 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := oneLeFinsupp (p := p) (Finset.ne_of_mem_erase hJA)
        nlinarith
      have h := (depAux_76 p K s n).mul (fMemDep_2 (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have hz0Aux : (∑ J ∈ (insert 0 (isRelBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra hNeA
      have := finsuppBound_13 hmem (mem_support_iff.2 hNeA)
      push_cast at this hI
      omega
    rw [hz0Aux, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (isRelBind p _ K Q).support,
      C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [eval10 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, depEq_5, depEqQ]
  refine ⟨(isRelBind p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hptAux, hclAux, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have hLogLeAbcStatement : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (mvPolyDep_3 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (mvPolyDep_3 p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := WVD.MulSubgroups.pow _ (WVD.MulSubgroups.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have hELeJ := depMemFinsupp (mvPolyDep_3 p K s n) monotoneMvPoly_2 algebraMapMembership_26 hSubEq_10 J
    have dependsOnAux_18 := depMemFinsupp (depAux_76 p K s n) m1 algebraMapMemDep_3 hOneBound_22 J
    have hprodJ := (mvPolyDep_3 p K s n).mul hLogLeAbcStatement hELeJ
    have hDepEq_11 := (depAux_76 p K s n).mul
        (fMemDep_2 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) dependsOnAux_18
    refine ⟨?_, ?_⟩
    · have := finsuppBound_13 hDepEq_11 (mem_support_iff.2 hc)
      linarith
    · have hc' := hprodJ I
      refine WVD.monotoneMvP _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : inrE (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else depAux_2 p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [depAux_2, nsmul_eq_mul] <;> positivity
      linarith
end affine
end Arithmetic.V.TaylorExpansionCore.Affine
namespace Arithmetic.V.TaylorExpansionCore
open APF.PPM.WCP MvPolynomial Arithmetic.V.TaylorExpansionCore.ToAlgHomApplyCoeToAlgHom Arithmetic.V.TaylorExpansionCore.Affine
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
end Arithmetic.V.TaylorExpansionCore
end
end
end

/- P.M39597 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
namespace SymmCompSelfSelfCompSymm
/-- 由Matrix.map_mul推出乘积恒等式。 -/
private theorem mul45 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
/-- 由Matrix.map_one推出matZ为一。 -/
private theorem matEqOne10 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matZ R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
/-- 由mulLin2推出matZ恒等式。 -/
private theorem sel2 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matZ R (selA ℤ f) =
    selA R f :=
  mulLin2 (Int.castRingHom R) f
/-- 改写后证明matZ恒等式。 -/
private theorem matrixEq_642 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matZ R (Matrix.transpose (selA ℤ f)) = Matrix.transpose (selA R f) := by
  show (Matrix.transpose (selA ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (sel2 R f)
/-- 改写后证明乘积为一。 -/
private theorem selEqOne (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    selA R e.symm * selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]
/-- 改写后证明乘积为一。 -/
private theorem selEqOne_3 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    selA R e * selA R e.symm = 1 := by
  rw [selE, e.symm_comp_self, one6]
/-- 逐步推得A.red恒等式。 -/
private theorem redEq_16 (A : AGG) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (htsAux : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (matZ ℚ t)) = (A.red P X).map (matZ _ t) := by
  refine le_antisymm ?_ (A.map_red_le_and_rel_le P t X).1
  have h := (A.map_red_le_and_rel_le P s (X.map (matZ ℚ t))).1
  rw [SMS.Sub.hIdL, ← mul45, hst, matEqOne10, SMS.Sub.matEqS] at h
  calc A.red P (X.map (matZ ℚ t))
      = ((A.red P (X.map (matZ ℚ t))).map (matZ _ s)).map (matZ _ t) := by
        rw [SMS.Sub.hIdL, ← mul45, htsAux, matEqOne10, SMS.Sub.matEqS]
    _ ≤ (A.red P X).map (matZ _ t) := SMS.Sub.monoE _ h
/-- 改写后证明A.red恒等式。 -/
private theorem redEq_20 (A : AGG) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.comap (selA ℚ e)) = (A.red P Z).comap (selA _ e) := by
  classical
  rw [← SMS.Sub.comapSmE (selEqOne ℚ e) (selEqOne_3 ℚ e),
    ← SMS.Sub.comapSmE (selEqOne _ e) (selEqOne_3 _ e), ← sel2,
    redEq_16 A P (selEqOne_3 ℤ e) (selEqOne ℤ e), sel2]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem selEq_3 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : funcGtCardEq b (selA S f) =
        selA R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [funcGtCardEq, selA]
    · simp [funcGtCardEq, selA, h', Ne.symm h']
  · simp [funcGtCardEq, selA, h]
/-- 改写后证明秩恒等式。 -/
private theorem arithActionEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (AlgClosZMod π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : arAct W (matrixFinrank ω π ι) x i = ∑ j,
        π.rkBd (ω j) • x (i, j) := by
  classical
  rw [arEqSum, Fintype.sum_prod_type]
  simp [matrixFinrank, ite_smul]
/-- 改写后证明和式恒等式。 -/
private theorem reprEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : AlgClosZMod π.1) * π.rkBd (ω a) = π.rkBd y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]
/-- 用外延性验证秩恒等式。 -/
private theorem matrixFinrankMulMap {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (funcGtCardEq ω t) = t.map π.rkBd * matrixFinrank ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [matrixFinrank, funcGtCardEq, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← reprEqFinrankBound ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _
/-- 用外延性验证funcGtCardEq恒等式。 -/
private theorem matrixOfApplyEq {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardEq E.b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]
/-- 分情形证明arAct恒等式。 -/
private theorem arithActionEq_130 {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    arAct W (Matrix.transpose (selA R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [arEqSum]
  by_cases h : j' = j
  · subst h; simp [selA, Matrix.transpose_apply]
  · simp [selA, Matrix.transpose_apply, h]
/-- 分情形证明A.red恒等式。 -/
private theorem redEqSubmSys (A : AGG) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (SMS.Sub.pi fun _ : J => U) = SMS.Sub.pi fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine SMS.Sub.smsIff.2 fun j => ?_
    have hU : (SMS.Sub.pi fun _ : J => U).map (selA ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [arAct7]
      exact SMS.Sub.smsIff.1 hy j
    have hle : (A.red P (SMS.Sub.pi fun _ : J => U)).map (selA _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← sel2]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [sel2]
    have := hle ⟨x, hx, rfl⟩
    rwa [arAct7] at this
  · intro x hx
    have hx' : x = ∑ j, arAct (A.res P).M.W (Matrix.transpose (selA (AlgClosZMod P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, arithActionEq_130]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (selA ℚ fun i : ι => (i, j))) ≤ SMS.Sub.pi fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine SMS.Sub.smsIff.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [arithActionEq_130] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [arithActionEq_130, h]
    have hle : (A.red P U).map (Matrix.transpose (selA _ fun i : ι => (i, j))) ≤
        A.red P (SMS.Sub.pi fun _ : J => U) := by
      rw [← matrixEq_642]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [matrixEq_642]
    exact hle ⟨_, SMS.Sub.smsIff.1 hx j, rfl⟩
/-- 逐点验证维数恒等式。 -/
private theorem submSystemEqV {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : SMS.{0} (AlgClosZMod π.1)} (V : M.Sub Unit) :
    (SMS.Sub.pi fun _ : Fin (finrank ℚ 𝔽) => V).map (matrixFinrank ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : arAct M.W (matrixFinrank ω π Unit) x = ∑ j, π.rkBd (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [arithActionEqFinrankBound]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (SMS.Sub.smsIff.1 hx j)
  · intro v hvAux
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : AlgClosZMod π.1) • v p.1, SMS.Sub.smsIff.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) hvAux
    · funext i
      rw [arithActionEqFinrankBound]
      calc ∑ j, π.rkBd (ω j) • ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) * π.rkBd (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [reprEqFinrankBound, map_one, one_smul]
/-- 逐点验证E.polyE恒等式。 -/
private theorem red_directSum {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.polyE π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polyE π S).directSum (E.polyE π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.directSum S') = ((E.st.e ι S).directSum (E.st.e κ S')).comap (selA ℚ e) := by
    rw [SMS.Sub.dirEqComap, map_inf, E.st.comap, E.st.comap, selEq_3, selEq_3]
    refine SMS.Sub.ext fun x => ?_
    simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.comapSmIff2, SMS.Sub.dirIffInl]
    rfl
  simp only [NumberFieldBasisFinrankActData.polyE]
  rw [hY, redEq_20, A.red_directSum]
  refine SMS.Sub.ext fun y => ?_
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := SMS.Sub.dirIffInl.1 (SMS.Sub.comapSmIff2.1 hx)
    refine SMS.Sub.dirIffInl.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [arithActionEqFinrankBound, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', hvAux, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact SMS.Sub.comapSmIff2.2 (SMS.Sub.dirIffInl.2 ⟨hu, hvAux⟩)
    · funext s
      rcases s with i | k
      · calc _ = arAct _ (matrixFinrank ω π ι) u i := by rw [arithActionEqFinrankBound, arithActionEqFinrankBound]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = arAct _ (matrixFinrank ω π κ) u' k := by rw [arithActionEqFinrankBound, arithActionEqFinrankBound]; rfl
          _ = y (Sum.inr k) := congrFun hv' k
end SymmCompSelfSelfCompSymm
open SymmCompSelfSelfCompSymm in
/-- 逐步推得该结论。 -/
theorem polynomialEqAct : ArithAllDegreesFormCond_38 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => red_directSum E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [NumberFieldBasisFinrankActData.polyE]
    rw [E.act, A.red_act, ← ((A.res π.1).act.hom g).app_map]
  · simp only [NumberFieldBasisFinrankActData.polyE]
    rw [E.st.map, matrixOfApplyEq]
    calc ((A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)).map (t.map π.rkBd)
        = ((A.red π.1 (E.st.e ι S)).map (matZ _ (funcGtCardEq ω t))).map (matrixFinrank ω π κ) := by
          rw [SMS.Sub.hIdL, SMS.Sub.hIdL, matrixFinrankMulMap]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (matZ ℚ (funcGtCardEq ω t)))).map (matrixFinrank ω π κ) :=
          SMS.Sub.monoE _ (A.map_red_le_and_rel_le π.1 _ _).1
  · simp only [NumberFieldBasisFinrankActData.polyE]
    rw [E.zEqW, redEqSubmSys, submSystemEqV]
end Arithmetic.AllDegreesForm
end
end

/- P.M95121 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  ConstTuple.ContainsSpecialLinearNumberField
open APF.PPM (sm6 finrankAux)
variable [CardAbs]
namespace ArithAllDegreesFormCond_40
/-- 改写后证明属于给定集合。 -/
theorem zMembership_9 {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)
section DyadSample
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → WittField p}
/-- 由submDep_8构造submSubfield_18。 -/
def submSubfield_18 (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → WittField p)
    (w : sm6 (IhCases L V)) :
    Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (submDep_8 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype
omit [Fintype L] in
/-- 由定义得属于submSubfield_18。 -/
theorem submSubfieldIffDep_2 {w : sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} :
    Q ∈ submSubfield_18 p dep N y w ↔ DepSubmDepCond p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
omit [Fintype L] in
/-- 由map_sup推出交恒等式。 -/
theorem submSubfieldEq_3 (w w' : sm6 (IhCases L V)) :
    submSubfield_18 p dep N y (w ⊓ w') = submSubfield_18 p dep N y w ⊔ submSubfield_18 p dep N y w' :=
  Submodule.map_sup _ _ _
omit [Fintype L] in
/-- 用归纳法证明属于submSubfield_18。 -/
theorem qMemSubmSubfield {w : sm6 (IhCases L V)} {l : List (sm6 (IhCases L V))}
    {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ submSubfield_18 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submSubfield_18 p dep N y x) :
    Q ∈ submSubfield_18 p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submSubfieldIffDep_2.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submSubfieldIffDep_2.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submSubfieldIffDep_2.2 ⟨h1, h2, h3⟩
end DyadSample
/-- 用归纳法证明submSubfield_18的上界。 -/
theorem submSubfieldBound_3 {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ}
    [Fact p.Prime] {N : ℝ}
    {y : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittField p} (x : CardZModCond ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y (sgElim κ n x j) ≤
        submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y (subgroupElim_3 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [subgroupElim_3]
    split_ifs with h'
    · rw [submSubfieldEq_3]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [subgroupElim_3]
    split_ifs
    · rw [submSubfieldEq_3]
      exact le_sup_of_le_left ih
    · exact ih
end ArithAllDegreesFormCond_40
open ArithAllDegreesFormCond_40
/-- 用归纳法证明该结论。 -/
theorem cardHk : ArithAllDegreesFormCond_40 := by
  intro cAux_3 mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ _ _ n s k c1 c2 ofNatH ofNat2 hAddLeL p _ z ρ pl g τ γ x N hA hρ _ hN _
  have dvdRflAlg := hAddLeL.le
  have hk : 1 ≤ k := by omega
  have c3A : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := intermediateFieldPos (s := s) hk
  have hNBound_7 : 3 ≤ intermediateFieldAux_2 k s * N := hAddLeL.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : mvPolyGt k = k * k + k := by rw [mvPolyGt]; ring
  have hkkCore : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ n s k p ρ pl ofNatH hk hρ
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n), r = evalWittVector p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → psIdl (ResGeo.PFC p) fun _ : ι => n,
    U = fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittField p,
    y' = valuesAux (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N hρ
  have hπ := mulNegOfNegOfPos_5 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N
  have hcp := mulNegOfNegOfPos_6 cAux_3 ι κ n s k c1 c2 ofNatH ofNat2 dvdRflAlg p z ρ pl N
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ Unit n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (max6 k s (j + 1) N : ℝ) ≤ mvPolyBound k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (valuePos_24 hk j) inlInr).le
  have hprodA : ∀ (j : ℕ) (P : Fin (max6 k s (j + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n),
      (∀ a, P a ∈ submSubfield_8 p n k r τ γ U j) →
      ∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ smDep p (subgroupAux_11 ι κ Unit n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, supEq_3]
    refine depBound_3 ?_ (powLeDep (infLeLeftNullLe j) _ (prodMemPow hP))
    have h1 := mul_le_mul_of_nonneg_right (mulBoundAux_25 (s := s) hk (j + 1)) inlInr.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ mvPolyGt k by linarith) (by linarith)
        (mul_pos (valuePos_24 hk j) inlInr).le
    linarith
  have hI : sm15 p (ResGeo.PFC p) n k r ≤ smDep p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine zMembership_9 (ev (ResGeo.PFC p) (fun _ : κ => n) r) fun a ha =>
        depBound_3 ?_ (supEq_3.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n,
          (∀ a, P a ∈ submSubfield_8 p n k r τ γ U i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s),
          R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        (∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (sgElim κ n x i) from
    fun i P hP R h1 h2 => submSubfieldIffDep_2.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Core
  subst hij
  have hs : 0 < s := i.pos
  have hNe2 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs i.2.le) inlInr.le
  have hqm : mvPolyGt k * max6 k s (i + 1) N + intermediateFieldIoc_2 k s (i + 1) * N ≤ intermediateFieldIoc_2 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (valuePos_40 hk).le
    rw [addEq_93 i.2]
    linarith
  have hOT : (∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ Unit n s)
      (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (hprodA i P hP) hR2Core) (by linarith)
  refine qMemSubmSubfield (submSubfieldIffDep_2.2 ⟨hOT, hCutEqMin i _ P (hm i) (fun a => (hP a).1) R hR1⟩)
      fun w hw => ?_
  obtain ⟨inrAevalIff, hplAux, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplAux
  obtain ⟨hDLeG, submonoidAux⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace hDLeG : (x.2.2.1 i f : ℕ) = g i := hDLeG
  have matrixAux_61 : g i ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastEq : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 submonoidAux
  have hCastLeEq : (g i : ℝ) ≤ k := Nat.cast_le.2 matrixAux_61
  show _ ∈ submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (((subgroupElim_3 κ n x i ⊓ singleLe κ n i) ⊓ natAddZeta κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (x.2.2.1 i f) + intermediateFieldAux_2 k s)))
  rw [submSubfieldEq_3, submSubfieldEq_3, submSubfieldEq_3, hDLeG]
  obtain ⟨Z₀, dependsOnAux_13⟩ : ∃ Z₀, Z₀ = submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (subgroupElim_3 κ n x i) ⊔
    submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (singleLe κ n i) ⊔ submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y'
        (natAddZeta κ n) ⊔
    submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i) + intermediateFieldAux_2 k s))) :=
          ⟨_, rfl⟩
  have aevalEqAeval : submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (subgroupElim_3 κ n x i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupOfLeLeftEq_2 : submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (singleLe κ n i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hLeSupOfLeLeftEq : submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y' (natAddZeta κ n) ≤ Z₀ :=
      dependsOnAux_13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos : submSubfield_18 p (subgroupAux_11 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i) + intermediateFieldAux_2 k s))) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_right
  rw [← dependsOnAux_13]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supId (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (supId (κ := κ) (φ := Unit) (s := s) p n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * intermediateFieldAux_2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, max6 k s (a + 1) N := ⟨_, rfl⟩
  have b1A : 3 * intermediateFieldAux_2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2A : (b : ℝ) ≤ 3 * intermediateFieldAux_2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * intermediateFieldAux_2 k s * N by positivity)]
  have hAddEqBy : (c : ℝ) ≤ 1 + 2 * mvPolyBound k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (rangeLeMul hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : mvPolyBound k s (i + 1) * N < max6 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := mulLeAdd_8 hk i.2
  have s2 := lamBound_18 hk i.2
  have hMulLeMulOfNonnegRightEq_7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeMulOfNonnegRightEq_8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩ : ∃ E, max6 k s (i + 1) N = E + b + c := by
    have : b + c ≤ max6 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ max6 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨max6 k s (i + 1) N - (b + c), by omega⟩
  have hEImpl : (max6 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have subalgebraAux_4 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0A : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U i) * smDep
      p _ _ 1 k) ^
      max6 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine pSExpand (y := k * k) ?_ hI ((nullBound_3 i).trans (depBound_3 hkkCore)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact depBound_3 (mul_le_mul_of_nonneg_right hCastLeEq (by linarith))
          (powDep (supEq_3.1 (logDetGt i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg : maxIntermediateField k s (i + 1) (g i) = g i *
          (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s := by
        rw [maxIntermediateField, maxAux_7, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤
            mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s by linarith) hOneLeCastEq
        linarith
      have := submSubfieldIffDep_2.2 (hπ i (maxIntermediateField k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (mulDep (supEq_3.2 hC) hR2Core) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLeEq subalgebraAux_4)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submSubfieldEq_3] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 valueNonpos this
    · rw [sm15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine zMembership_9 (ev (ResGeo.PFC p) (fun _ : κ => n) r)
          (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupp3.1 (powLeDep_2 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupp.1 (powLeDep inf_le_right b hB) a ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := submSubfieldIffDep_2.2 (hY i a _ _ (by linarith) (mulDep (supEq_3.2 hC) hR2Core)
          (by push_cast; linarith))
      rw [submSubfieldEq_3] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 hLeSupOfLeLeftEq this
    · rw [hc]
      refine nullLeZ (fun a => max6 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC' : C ∈ smDep p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine depBound_3 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkCore c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mulDep (hprodA j P' hP') hR2Core)
          (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (supId p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJA => ?_)).1 (hLeSupOfLeLeftEq_2 (submSubfieldIffDep_2.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aevalEqAeval (submSubfieldBound_3 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ (⟨j, hjs⟩ : Fin s))) (intermediateFieldIoc k s (i + 1) * N) :=
            depIffSupp.2 fun a ha =>
          (suppLeSumLe (memFilterMemUnivLe (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (depIffSupp.1 hR1 a ha)
        refine depBound_3 ?_ (mulDep ((hS J hJA).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (intermediateFieldBound_4 hk (show j + 1 < i + 1 by omega) i.2) inlInr.le
        show _ ≤ intermediateFieldIoc k s (j + 1) * N
        linarith
      · refine depBound_3 ?_ (mulDep (hS J hJA).2.1 hR2Core)
        have := mul_le_mul_of_nonneg_right (leInductionBaseLe hk (show j + 1 ≤ i from hj) i.2.le) inlInr.le
        show _ ≤ intermediateFieldIoc_2 k s (j + 1) * N
        linarith
  exact hle (prodMemPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)
end Arithmetic.ConstTuple.AtomDep.Over
end
end
