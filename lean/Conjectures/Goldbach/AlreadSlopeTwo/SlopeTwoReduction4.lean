import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders4
import Conjectures.Goldbach.AlreadSlopeTwo.PrimeErrors
import Conjectures.Goldbach.AlreadSlopeTwo.RankComparison3
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders5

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

/-! 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 假设高度超出斜率二的上界。构造同一点上既必须消失又非零的维特坐标多项式，导出矛盾。 -/

section -- P.M77259
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E
/-- 逐步推得条件 MaxCond_10。 -/ theorem maxCond_3 : MaxCond_10 := by
  intro Q x w w' hQ hx hww
  exact ⟨hx.le.trans (zpow_le_zpow_right₀ hQ hww)⟩
/-- 用线性估计证明条件 MaxCond_15。 -/ theorem maxCond_6 : MaxCond_15 := by
  intro Q x y w w' hQ hx hy
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hAevalGtElim]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) (zpow_nonneg (by linarith) _)
/-- 逐步推得条件 MaxCond_14。 -/ theorem maxCond : MaxCond_14 := by
  intro Q x y w w' hQ hx hy
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  have hQ1Aux : (1:ℝ) ≤ Q := by linarith
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  have h1 : Q ^ w ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_left _ _)
  have h2 : Q ^ w' ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_right _ _)
  have h3 : Q ^ (max w w' + 1) = Q ^ (max w w') * Q := by rw [zpow_add₀ hAevalGtElim, zpow_one]
  have h4 : 0 ≤ Q ^ (max w w') := zpow_nonneg (by linarith) _
  have h5 : Q ^ (max w w') * 2 ≤ Q ^ (max w w') * Q := mul_le_mul_of_nonneg_left hQ2Aux h4
  have hx' := abs_le.mp (hx.le.trans h1)
  have hy' := abs_le.mp (hy.le.trans h2)
  rw [h3, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
/-- 利用单调性证明条件 CardCondCond_17。 -/ theorem absPowMulComm : CardCondCond_17 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.le
/-- 逐步推得条件 CardCond_41。 -/ theorem cardCond_27 : CardCond_41 := by
  intro Q x w hQ hx
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  set m : ℤ := (w + 1) / 2 with hm
  have hwmAux : w ≤ m + m := by omega
  have isMaxAux12 : 0 ≤ Q ^ m := zpow_nonneg (by linarith) _
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 : x ≤ Q ^ m * Q ^ m := by
    calc x ≤ |x| := le_abs_self x
      _ ≤ Q ^ w := hx.le
      _ ≤ Q ^ (m + m) := zpow_le_zpow_right₀ hQ1Aux hwmAux
      _ = Q ^ m * Q ^ m := zpow_add₀ hAevalGtElim m m
  calc √x ≤ √(Q ^ m * Q ^ m) := Real.sqrt_le_sqrt h1
    _ = Q ^ m := Real.sqrt_mul_self isMaxAux12
/-- 用归纳法证明 (n : ℝ) + 1 ≤ 2 ^ n。 -/ theorem addLePow_253 (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
/-- 利用单调性证明条件 CardCond_34。 -/ theorem cardCond_32 : CardCond_34 := by
  intro Q k hQ
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  refine ⟨?_⟩
  rw [zpow_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k:ℝ) ≤ 2 ^ k := by linarith [addLePow_253 k]
    _ ≤ Q ^ k := by gcongr
/-- 逐步推得条件 CardCond_32。 -/ theorem cardCond_30 : CardCond_32 := by
  intro ι Q s f w k hQ hcard hf
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ).ne'
  have hAevalEqZero_2 : 0 ≤ Q ^ w := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).le
    _ = (s.card : ℝ) * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := mul_le_mul_of_nonneg_right hcard hAevalEqZero_2
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hAevalGtElim, zpow_natCast]
end Arithmetic.E.PairUpper
end
end

section -- P.M40554
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
open APF APF.PPM.WCP MvPolynomial
/-- 给出 valuationBoundDep 的逐点定义。 -/ def valuationBoundDep (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : Pt p ι (psIdl K fun _ : Fin d => n) :=
  Pt.valBd3 (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)
/-- 规定赋值所需满足的全称条件。 -/ def PrimeCharPCond_89 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : psIdl K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (valuationBoundDep p n K dep Ξ) R) = ev K dep (Pt.valBd3 (fun l => n - dep l) fun l => eval z (Ξ l)) R
/-- 要求左端元素属于 smDep p (fun _ : Fin d => n) K 1 (e₀ * N)。 -/ def PrimeCharPCond_111 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : psIdl K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ smDep p dep K 1 N → ev K dep (valuationBoundDep p n K dep Ξ) R ∈ smDep p (fun _ : Fin d => n) K 1 (e₀ * N)
/-- 要求左端元素属于 smDep4 (fun _ : Fin d => n) K y 1 θ。 -/ def PrimeCharPCond_90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : psIdl K dep),
    (∀ l, dep l ≤ n) → R ∈ smDep4 dep K (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ smDep4 (fun _ : Fin d => n) K y 1 θ
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
end
end

section -- P.M73606
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
open APF APF.PPM.WCP APF.PPM.WCP.ArFm MvPolynomial WVD
namespace Index
section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : MulSubgroups S} {m : ℕ} {σ : Type}
/-- 用归纳法证明关于维特向量的断言。 -/ theorem mvPolyEval_10 {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, AnalyticAtH Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) : AnalyticAtH Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).ofeqA (add_zero 0)
/-- 用归纳法证明关于维特向量的断言。 -/ theorem mvPolySubmod (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, AnalyticAtH Φ 0 m (c i)) (hu : ∀ i, AnalyticAtH Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) : AnalyticAtH Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, AnalyticAtH Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using AnalyticAtH.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) = (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) = (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).ofeqA (add_zero γ)).add (((mvPolyEval_10 hf hc P).mul (hu i)).ofeqA (zero_add γ))
end surjectiveEqCoeff
/-- 求出 Pt.valBd3 k (Pt.map f z) 的等价表达式。 -/ theorem valuationBoundEq_42 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : Pt p ι S) : Pt.valBd3 k (Pt.map f z) = Pt.map f (Pt.valBd3 k z) := by
  funext l
  ext j
  simp only [coeff22, Pt.map, WittVector.map_coeff, map_pow]
/-- 求出 eval₂ (WittVector.map f) (Pt.map f y) P 的等价表达式。 -/
theorem evalEqWittVector {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) : eval₂ (WittVector.map f) (Pt.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl
end Index
open Index in
/-- 逐点验证条件 PrimeCharPCond_90。 -/ theorem depOut : PrimeCharPCond_90 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := dep10 (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotoneMvP _ hxy hQ
  have hK : ∀ c : K, algebraMap K (psIdl K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change algIndepEqZero _ K y (algebraMap K _ c) ∈ (mvP14 K _).F 0
    rw [AlgHom.commutes]
    exact mvPMem _ c
  have hC : ∀ c : K, (C c : psIdl K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : Pt p ι (psIdl K fun _ : Fin d => n) := Pt.valBd3 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)) - fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) = Pt.map (algebraMap K (psIdl K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [evalEqWittVector]
    rfl
  have e : valuationBoundDep p n K dep Ξ = Pt.map (algebraMap K _) (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, subE75, e1, valuationBoundEq_42, add_sub_cancel]
    rfl
  have h : ev K dep η (algIndepEqZero dep K (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈ Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine depMem7 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeffPow (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine mvPolySubmod hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [Pt.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := depMem9 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sumEqFinsupp hn]
      exact mul_lt_mul_of_pos_right (depIffSupp5.1 hR a ha) (by positivity)
  rw [dep13, ← e] at h
  refine depIffSupp5.2 fun a ha => ?_
  have h1 := mvPIffSupp.1 h a ha
  have h2 : Finsupp.weight (fun v => -(dep3 p n Finset.univ v : ℤ)) a = -((Finsupp.weight (dep3 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsupp2]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, finsuppEqPow3] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
end
end

section -- P.M53060
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
open APF APF.PPM.WCP MvPolynomial
namespace ArakDeg
open APF.PPM.WCP.ArFm
variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WVD.MulSubgroups S} {m : ℕ} {σ : Type}
/-- 用归纳法证明关于维特向量的断言。 -/ theorem mvPolyEval_10 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WVD.AnalyticAtH Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  have hc : WVD.AnalyticAtH Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
omit [Fact p.Prime] in
/-- 化简后得到左端表达式等于 (Finsupp.weight (dep3 p n T) a : ℕ)。 -/
theorem finsuppEq_72 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : ProjH dep) :
    Finsupp.weight (fun v => (dep3 p n T v : ℤ)) a = (Finsupp.weight (dep3 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
end ArakDeg
open ArakDeg ArFm in
/-- 改写后证明条件 PrimeCharPCond_111。 -/ theorem depOut_2 : PrimeCharPCond_111 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn powerSeriesCoeff_13 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (dep4 p (fun _ : Fin d => n) K n Finset.univ).F := WVD.monotoneMvP _
  have h : ev K dep (valuationBoundDep p n K dep Ξ) R ∈ (dep4 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine depMem7 _ hm (fun c => WVD.mvPMem _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeffPow (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)) l
        (mvPolyEval_10 hm (fun c => WVD.mvPMem _ c) zero_le_one (fun i => ?_) (powerSeriesCoeff_13 l)) (le_refl j)
      simpa using depMem3 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sumEqFinsupp hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (depIffSupp.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [finsuppEq_72, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsuppEqPow3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
end
end

section -- P.M42007
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
open APF APF.PPM.WCP MvPolynomial
namespace EndImageCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
/-- 利用外延性证明维特向量的等式。 -/ theorem wittVectorEqEval_4 {d n : ℕ} (z : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : psIdl K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : psIdl K (fun _ : Fin d => n) →+* K)
        (aevalId p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]
/-- 求出 WittVector.truncate n (eval x P) 的等价表达式。 -/ theorem wittVectorEq_112 {d n : ℕ} {x y : Fin d → WittVector p K} (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) : WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i
end EndImageCond
open EndImageCond in
/-- 利用外延性证明条件 PrimeCharPCond_89。 -/ theorem depSubfieldEq : PrimeCharPCond_89 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (eval z (Ξ l)) := by
    rw [wittVectorEqEval_4]
    exact wittVectorEq_112 (fun i => wittVecE2 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, Pt.valBd3, WittVector.iterate_frobenius_coeff, Pt.map,
    WittVector.map_coeff, valuationBoundDep, Pt.valBd3, WittVector.iterate_frobenius_coeff, map_pow, hj]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeffTheory
end
end

section -- P.M59744
open MvPolynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP ConstTuple
/-- 分情况证明 PrimeDepCond_8 B。 -/
theorem depSubfield_3 (h₁ : DepMapCoeffTheory.PrimeCharPCond_89) (h₂ : DepMapCoeffTheory.PrimeCharPCond_111) (h₃ : DepMapCoeffTheory.PrimeCharPCond_90) {B : ℕ → ℕ → ℕ → ℕ}
    (normLePow : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : psIdl (ResGeo.PFC p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ _ 1 N → (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ smDep4 _ _ (wittVec2 p _ ω) 1 θ) → Q = 0) :
    PrimeDepCond_8 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I _ => ?_
  have hdegAux : D p (ResGeo.PFC p) I Q ∈ smDep p dep (ResGeo.PFC p) 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → D p (ResGeo.PFC p) I Q ∈ smDep4 dep (ResGeo.PFC p)
        (Pt.valBd3 (fun l => n - dep l) fun l => eval (wittVec2 p (ResGeo.PFC p) ω) (Ξ l)) 1 θ := fun ω h => depIffSupp5.2 fun a ha => by
      have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
      have h2 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a := suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
      linarith
  have h0 := normLePow d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn powerSeriesCoeff_13 hdegAux)
    fun ω h => h₃ p _ ι dep d n Ξ (wittVec2 p (ResGeo.PFC p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M39032
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
/-- 由 depSubfield_3 推出 ArFm。 -/ theorem constantTuple : ArFm := depSubfield_3 DepMapCoeffTheory.depSubfieldEq DepMapCoeffTheory.depOut_2 DepMapCoeffTheory.depOut
  fun d n M p _ hp => ConstTuple.qEqZero_4 d n M p hp _
open APF.PPM.WCP in
/-- 逐步推得最小值的等式。 -/ theorem minGt_2 : PrimeDepCond_8 fun d n M => min (WittVan.arIneq d n M) (ConstTuple.arTuple2 d n M) := by
  refine depSubfield_3 DepMapCoeffTheory.depSubfieldEq DepMapCoeffTheory.depOut_2 DepMapCoeffTheory.depOut fun d n M p _ => ?_
  rcases le_total (WittVan.arIneq d n M) (ConstTuple.arTuple2 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => WittVan.arithmeticAux_132 d n M p hp _ θ Q hθ
      (depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstTuple.qEqZero_4 d n M p hp _
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end

section -- P.M45100
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 用归纳法证明q的等价条件。 -/ theorem submodSubmodIff_9 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : smDep5 p dep (ResGeo.PFC p) N} (x₀ : sm6 (IhCases ι V)) (l : List (sm6 (IhCases ι V))) :
    q ∈ smSm3 p dep N y (sm6.sm45 x₀ l) ↔ q ∈ smSm3 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ smSm3 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ smSm3 p dep N y a ⊓ smSm3 p dep N y (sm6.sm45 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto
variable [CardAbs]
/-- 改写后证明smSm3的比较关系。 -/ theorem submodSubmodBound_3 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (i : Fin s) :
    smSm3 p (subgroupAux_11 ι κ φ n s) N y (ConstTuple.singleLe κ n i) ≤ smSm3 p (subgroupAux_11 ι κ φ n s) N y (singleLe κ n i) := by
  intro q hq
  unfold ConstTuple.singleLe at hq
  unfold singleLe
  rw [submodSubmodIff_9] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨traceEnd_2 g, by simp, rfl⟩)
/-- 由 h 推出 CardMvPolyCond_6。 -/ theorem sizedSupLeSupRight : CardMvPolyCond_6 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p _ N y' hρ hy i B A DA h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized.sizedSupLeSupRight h ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hρ hy i B A DA h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (submodSubmodBound_3 i) _ hA⟩
/-- 由 h 推出 CardMvPolyCond_7。 -/ theorem sizedSupLeSupRight_2 : CardMvPolyCond_7 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p _ N y' hu hy i f gg E A DA h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized.sizedSupLeSupRight_2 h ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hu hy i f gg E A DA h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (submodSubmodBound_3 i) _ hA⟩
/-- 由 h 推出 CardMvPolyCond_8。 -/ theorem hcongSupEq : CardMvPolyCond_8 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p _ N y' hy i C A ElimCardValSubringCond DA h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := Sized.hcongSupEq h ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hy i C A ElimCardValSubringCond DA h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, submodSubmodBound_3 i hA⟩
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M91189
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
namespace FactorialOrderCond_2
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明关于理想的断言。 -/ theorem finiteMultiplicityAsIdeal (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) :
    FiniteMultiplicity v.asIdeal (Ideal.span {x}) := FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
/-- 改写后证明 valIdL v (x * y) = valIdL v x + valIdL v y。 -/ theorem orderEq_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valIdL v (x * y) = valIdL v x + valIdL v y := by
  unfold valIdL
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (by rw [Ideal.span_singleton_mul_span_singleton]; exact finiteMultiplicityAsIdeal v (mul_ne_zero hx hy))
/-- 用归纳法证明 valIdL v (x ^ j) = j * valIdL v x。 -/
theorem orderEq_3 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (j : ℕ) : valIdL v (x ^ j) = j * valIdL v x := by
  induction j with
  | zero =>
    rw [pow_zero, zero_mul]
    unfold valIdL
    exact (multiplicity_eq_zero (finiteMultiplicityAsIdeal v one_ne_zero)).2 (by
      rw [Ideal.dvd_span_singleton]
      exact fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h))
  | succ j ih => rw [pow_succ, orderEq_2 v (pow_ne_zero _ hx) hx, ih]; ring
/-- 改写后证明 x ∈ v.asIdeal ^ j ↔ j ≤ valIdL v x。 -/ theorem orderIffIdeal (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (j : ℕ) :
    x ∈ v.asIdeal ^ j ↔ j ≤ valIdL v x := by
  rw [← Ideal.dvd_span_singleton]
  exact (finiteMultiplicityAsIdeal v hx).pow_dvd_iff_le_multiplicity
/-- 选取 N 使 (N : 𝓞 F) ∈ v.asIdeal ^ j。 -/ theorem asIdealLtN (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    ∃ N : ℕ, (N : 𝓞 F) ∈ v.asIdeal ^ j ∧ 0 < N := by
  refine ⟨Ideal.absNorm v.asIdeal ^ j, ?_, ?_⟩
  · push_cast
    exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) j
  · exact pow_pos (Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)) j
/-- 改写后证明 RedBaseCond 2 x。 -/ theorem idealAbsNorm_9 (hT : KaehlerDifferentialCond) (hL : NumFieldHeightOneSpectrum_11) (x : 𝓞 F)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ idealAux_15 F → ¬ v.asIdeal ^ (e + 1) ∣ idealAux_15 F → x ∈ v.asIdeal ^ e) : RedBaseCond 2 x :=
  hT _ x (hL F x fun v e h1 h2 => by
    obtain ⟨N, hN, inlInr⟩ := asIdealLtN v (e - 1)
    exact ⟨0, N, hN, inlInr, by rw [zero_pow inlInr.ne', sub_zero]; exact hx v e h1 h2⟩)
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
/-- 化简后得到 varLocalHeight (1 : 𝓞 F) = 0。 -/ theorem endAux_5 : varLocalHeight (1 : 𝓞 F) = 0 := by simp [varLocalHeight, NumberField.house]
/-- 给出 varLocalHeight (x ^ j) 的上界。 -/ theorem powLeMul (x : 𝓞 F) (j : ℕ) : varLocalHeight (x ^ j) ≤ j * varLocalHeight x := by
  induction j with
  | zero => simp [endAux_5]
  | succ j ih =>
    rw [pow_succ]
    have := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F (x ^ j) x).1
    push_cast
    linarith
/-- 借助整数运算证明 ![a, b, a + b] j ≠ 0 等条件。 -/ theorem addNeHeightOneSpectrum {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : ElimInrH x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ varLocalHeight (![a, b, a + b] j) ≤ θ ∧ varLocalHeight (![b, a, a] j) ≤ θ ∧
      ∀ v : HeightOneSpectrum (𝓞 F), valIdL v (![a, b, a + b] j) + valIdL v (![b, a, a] j) ≤ valIdL v (a * b * (a + b)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc : a + b ≠ 0 := right_ne_zero_of_mul h0
  obtain ⟨la, lb, lc, -⟩ := hB.le
  have hordAux : ∀ v, valIdL v (a * b * (a + b)) = valIdL v a + valIdL v b + valIdL v (a + b) := fun v => by
    rw [orderEq_2 v (mul_ne_zero ha hb) hc, orderEq_2 v ha hb]
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> refine ⟨by assumption, by assumption, by assumption, by assumption, fun v => by rw [hordAux v]; omega⟩
/-- 给出 3 * multiplicityAsIdeal v 的上界。 -/ theorem mulLeValEq {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : ElimInrH x θ a b) (v : HeightOneSpectrum (𝓞 F)) :
    3 * multiplicityAsIdeal v ≤ valIdL v (a * b * (a + b)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc : a + b ≠ 0 := right_ne_zero_of_mul h0
  have hD : idealAux_15 F ≤ v.asIdeal ^ multiplicityAsIdeal v :=
    le_trans Ideal.mul_le_left (Ideal.le_of_dvd (pow_multiplicity_dvd v.asIdeal (differentIdeal ℤ (𝓞 F))))
  have hm : ∀ z ∈ idealAux_15 F, z ≠ 0 → multiplicityAsIdeal v ≤ valIdL v z := fun z hz hz0Aux => (orderIffIdeal v hz0Aux _).1 (hD hz)
  rw [orderEq_2 v (mul_ne_zero ha hb) hc, orderEq_2 v ha hb]
  have h1 := hm a hB.mem.1 ha
  have h2 := hm b hB.mem.2 hb
  have h3 := hm (a + b) (Ideal.add_mem _ hB.mem.1 hB.mem.2) hc
  omega
/-- 用多项式估计证明 θ 非负。 -/ theorem valueNonneg_50 {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : ElimInrH x θ a b) : 0 ≤ θ := by
  have h1 := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).1
  refine le_trans ?_ hB.le.2.2.2
  unfold logFinrank_4
  exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))])
/-- 证明 RedBaseCond 2 x。 -/ theorem differentIdealAux (hT : KaehlerDifferentialCond) (hL : NumFieldHeightOneSpectrum_11) (x : 𝓞 F)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ idealAux_15 F →
      ¬ v.asIdeal ^ (e + 1) ∣ idealAux_15 F → ∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - z ^ N ∈ v.asIdeal ^ e) : RedBaseCond 2 x :=
  hT _ x (hL F x hx)
/-- 化简后得到 varLocalHeight (0 : 𝓞 F) = 0。 -/ theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by simp [varLocalHeight, NumberField.house]
/-- 化简后得到 f.e 为正。 -/ theorem valuePos_160 {r : ℕ} (f : FrameTopSideSideData r) : 0 < f.e := by
  rcases f with f | f <;> simp [FrameTopSideSideData.e]
/-- 用反证法证明 e ≤ multiplicityAsIdeal v + 1。 -/ theorem eLeAdd_3 (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) (he : v.asIdeal ^ e ∣ idealAux_15 F) :
    e ≤ multiplicityAsIdeal v + 1 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = δ := ⟨_, rfl⟩
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR0Aux : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD0 (le_bot_iff.1 (h ▸ Ideal.le_radical))
  have hAsIdealIff : ¬ IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  have hP0 : v.asIdeal ≠ 0 := v.ne_bot
  have hPp : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  have fin : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → FiniteMultiplicity v.asIdeal I := fun I hI =>
    FiniteMultiplicity.of_not_isUnit hAsIdealIff hI
  obtain ⟨D', hD'⟩ := pow_multiplicity_dvd v.asIdeal (differentIdeal ℤ (𝓞 F))
  rw [hδ] at hD'
  have hAsIdealEqBy_3 : ¬ v.asIdeal ∣ D' := by
    intro h
    have h1 : v.asIdeal ^ (δ + 1) ∣ differentIdeal ℤ (𝓞 F) := by
      rw [pow_succ, hD']
      exact mul_dvd_mul_left _ h
    have := ((fin _ hD0).pow_dvd_iff_le_multiplicity).1 h1
    omega
  have hle : v.asIdeal * D' ≤ (differentIdeal ℤ (𝓞 F)).radical := by
    intro z hz
    refine ⟨δ + 1, ?_⟩
    rw [hD']
    have h1 := Ideal.pow_mem_pow hz (δ + 1)
    rw [mul_pow] at h1
    exact Ideal.mul_mono (Ideal.pow_le_pow_right (Nat.le_succ _)) (Ideal.pow_le_self (Nat.succ_ne_zero _)) h1
  have hR2Impl : ¬ v.asIdeal ^ 2 ∣ (differentIdeal ℤ (𝓞 F)).radical := by
    intro h
    have h2 : v.asIdeal ^ 2 ∣ v.asIdeal * D' := Ideal.dvd_iff_le.2 (le_trans hle (Ideal.le_of_dvd h))
    rw [pow_two] at h2
    exact hAsIdealEqBy_3 ((mul_dvd_mul_iff_left hP0).1 h2)
  have hMultiplicityEqBy : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)).radical ≤ 1 := by
    by_contra h
    exact hR2Impl (((fin _ hR0Aux).pow_dvd_iff_le_multiplicity).2 (by omega))
  have hmul := multiplicity_mul hPp (fin _ (mul_ne_zero hD0 hR0Aux))
  have := ((fin _ (mul_ne_zero hD0 hR0Aux)).pow_dvd_iff_le_multiplicity).1 he
  unfold idealAux_15 at this
  unfold multiplicityAsIdeal
  omega
/-- 选取 ϖ 使 ϖ ≠ 0。 -/ theorem asIdealEqIdeal (v : HeightOneSpectrum (𝓞 F)) : ∃ ϖ : 𝓞 F, ϖ ≠ 0 ∧ valIdL v ϖ = 1 := by
  have hNeA : v.asIdeal ^ 2 ≠ v.asIdeal := by
    intro h
    have h1 : v.asIdeal * v.asIdeal = v.asIdeal * 1 := by rw [mul_one, ← pow_two, h]
    have := mul_left_cancel₀ (show v.asIdeal ≠ 0 from v.ne_bot) h1
    exact v.isPrime.ne_top (by rw [this, Ideal.one_eq_top])
  obtain ⟨ϖ, hϖ, hValEqPowLtOne_2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) hNeA)
  have h0 : ϖ ≠ 0 := fun h => hValEqPowLtOne_2 (h ▸ Submodule.zero_mem _)
  refine ⟨ϖ, h0, le_antisymm ?_ ?_⟩
  · by_contra h
    exact hValEqPowLtOne_2 ((orderIffIdeal v h0 2).2 (by omega))
  · exact (orderIffIdeal v h0 1).1 (by rwa [pow_one])
/-- 用反证法证明 z ≠ 0 等条件。 -/ theorem valuationEqEqK (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} (hc : c ≠ 0)
    (hz : z - c ∈ v.asIdeal ^ (valIdL v c + 1)) : z ≠ 0 ∧ valIdL v z = valIdL v c := by
  have hc1 : c ∉ v.asIdeal ^ (valIdL v c + 1) := fun h => by
    have := (orderIffIdeal v hc _).1 h
    omega
  have hz0Aux : z ≠ 0 := by
    rintro rfl
    rw [zero_sub, Ideal.neg_mem_iff] at hz
    exact hc1 hz
  refine ⟨hz0Aux, le_antisymm ?_ ?_⟩
  · by_contra h
    have := Ideal.sub_mem _ ((orderIffIdeal v hz0Aux _).2 (by omega : valIdL v c + 1 ≤ valIdL v z)) hz
    rw [sub_sub_cancel] at this
    exact hc1 this
  · refine (orderIffIdeal v hz0Aux _).1 ?_
    have := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) hz) ((orderIffIdeal v hc _).2 le_rfl)
    rwa [sub_add_cancel] at this
/-- 用线性估计证明 varLocalHeight z ≤ Real.log B。 -/ theorem logBound_46 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    varLocalHeight z ≤ Real.log B := by
  unfold varLocalHeight
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB ?_)
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  rw [NumberField.canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)
/-- 以 Real.log (Ideal.absNorm (Ideal.span {x})) 为上界。 -/ theorem valuationEqLeLog {x : 𝓞 F} (hx : x ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (valIdL v x : ℝ) * eNNRealLeMetric v ≤ Real.log (Ideal.absNorm (Ideal.span {x})) := by
  have hdvd : ∏ v ∈ S, v.asIdeal ^ valIdL v x ∣ Ideal.span {x} := by
    refine Finset.prod_dvd_of_coprime ?_ fun v _ => pow_multiplicity_dvd _ _
    intro v _ w _ hvw
    exact IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun h => hvw (HeightOneSpectrum.ext h)))
  have inlInr : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero inlInr) (map_dvd Ideal.absNorm hdvd)
  rw [map_prod] at hle
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), 0 < Ideal.absNorm v.asIdeal := fun v =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (valIdL v x : ℝ) * eNNRealLeMetric v
      = Real.log (∏ v ∈ S, ((Ideal.absNorm (v.asIdeal ^ valIdL v x) : ℕ) : ℝ)) := by
        rw [Real.log_prod]
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_pow, Nat.cast_pow, Real.log_pow]
          rfl
        · intro v _
          have := hpos v
          rw [map_pow, Nat.cast_pow]
          positivity
    _ ≤ _ := by
        refine Real.log_le_log ?_ (by exact_mod_cast hle)
        refine Finset.prod_pos fun v _ => ?_
        have := hpos v
        rw [map_pow, Nat.cast_pow]
        positivity
/-- 给出 Real.log (Ideal.absNorm (Ideal.span {x})) 的上界。 -/ theorem logLeMax_2 {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) ≤ finrank ℚ F * varLocalHeight x := by
  have h := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F x x).2
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm intHt at h
  rw [div_le_iff₀ hd] at h
  rw [Ideal.absNorm_span_singleton]
  calc Real.log ((Algebra.norm ℤ x).natAbs : ℝ) ≤ Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact Real.log_le_log (by
          have : (Algebra.norm ℤ x) ≠ 0 := by
            rwa [Ne, Algebra.norm_eq_zero_iff]
          positivity) (le_max_right _ _)
    _ ≤ _ := by linarith
/-- 给出 Real.log (Ideal.absNorm (idealAux_15 F)) 的上界。 -/ theorem logLeFinrank_11 :
    Real.log (Ideal.absNorm (idealAux_15 F)) ≤ 2 * (finrank ℚ F * logRootDiscr F) := by
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have transcendentalZMod : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hdvd : (differentIdeal ℤ (𝓞 F)).radical ∣ differentIdeal ℤ (𝓞 F) := Ideal.dvd_iff_le.2 Ideal.le_radical
  have hR := Nat.le_of_dvd transcendentalZMod (map_dvd Ideal.absNorm hdvd)
  have hIdealEqPosOfNeZero : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical := Nat.pos_of_ne_zero fun h => by
    rw [Ideal.absNorm_eq_zero_iff] at h
    exact hD0 (le_bot_iff.1 (h ▸ Ideal.le_radical))
  have hd0Aux : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hd : (finrank ℚ F : ℝ) * logRootDiscr F = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := by
    unfold logRootDiscr
    rw [NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F), Nat.cast_natAbs, Int.cast_abs]
    field_simp
  unfold idealAux_15
  rw [map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), hd]
  have := Real.log_le_log (by exact_mod_cast hIdealEqPosOfNeZero) (by exact_mod_cast hR :
    ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical : ℕ)  : ℝ) ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)))
  linarith
/-- 分情况证明 x ∣ z。 -/ theorem xDvdZ {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), valIdL v x ≤ valIdL v z) : x ∣ z := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.dvd_iff_le]
  have hx' : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hz' : Ideal.span {z} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hx' hz', Multiset.le_iff_count]
  intro P
  by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})
  · have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hvAux := h ⟨P, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    unfold valIdL at hvAux
    rwa [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible, normalize_eq] at hvAux
  · rw [Multiset.count_eq_zero.2 hP]
    exact Nat.zero_le _
/-- 改写后证明 Real.posLog (w (z : F)) ≤ varLocalHeight z。 -/ theorem posLogBound_5 (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ varLocalHeight z := by
  have hwz : w (z : F) ≤ house (z : F) := by
    rw [← InfinitePlace.norm_embedding_eq w, NumberField.house, ← NumberField.canonicalEmbedding.apply_at]
    exact norm_le_pi_norm _ _
  rw [Real.posLog_def]
  refine max_le (valueNonneg_7 z) ?_
  change Real.log (w (z : F)) ≤ varLocalHeight z
  unfold varLocalHeight
  rcases (apply_nonneg w (z : F)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (le_max_left _ _)
  · exact Real.log_le_log h (le_trans hwz (le_max_right _ _))
/-- 逐步推得绝对范数的比较关系。 -/ theorem infinitePlaceLeFinrank_6 {Q L : 𝓞 F} (hQ : Q ≠ 0) :
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) + Real.log (Ideal.absNorm (Ideal.span {Q})) ≤
      finrank ℚ F * (varLocalHeight L + varLocalHeight Q) := by
  have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hQ
  have hw : ∀ w : InfinitePlace F, 0 < w (Q : F) := fun w => InfinitePlace.pos_iff.2 hQF
  have hprodA : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Q : F)) = Real.log (Ideal.absNorm (Ideal.span {Q})) := by
    have h1 := InfinitePlace.prod_eq_abs_norm (Q : F)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    have h2 : ((Algebra.norm ℤ Q : ℤ) : ℝ) = ((Algebra.norm ℚ (Q : F) : ℚ) : ℝ) := by
      rw [← Algebra.coe_norm_int, Rat.cast_intCast]
    rw [h2, ← Rat.cast_abs, ← h1, Real.log_prod]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Real.log_pow]
    · intro w _
      exact pow_ne_zero _ (hw w).ne'
  have htermA : ∀ w : InfinitePlace F, Real.posLog (w ((L : F) / Q)) + Real.log (w (Q : F)) ≤ Real.posLog (w (L : F)) + Real.posLog (w (Q : F)) := fun w => by
    rw [map_div₀, div_eq_mul_inv]
    have h1 := Real.posLog_mul (x := w (L : F)) (y := (w (Q : F))⁻¹)
    have h2 := Real.posLog_sub_posLog_inv (x := w (Q : F))
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((L : F) / Q)) + Real.log (Ideal.absNorm (Ideal.span {Q}))
      = ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w ((L : F) / Q)) + Real.log (w (Q : F))) := by
        rw [← hprodA, ← Finset.sum_add_distrib]
        simp only [mul_add]
    _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (varLocalHeight L + varLocalHeight Q) := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := htermA w
        have := posLogBound_5 w L
        have := posLogBound_5 w Q
        linarith
    _ = finrank ℚ F * (varLocalHeight L + varLocalHeight Q) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq
/-- 改写后证明左端元素属于 v.asIdeal。 -/ theorem idealMemAsIdeal (v : HeightOneSpectrum (𝓞 F)) (t : 𝓞 F) (j : ℕ) :
    t ^ (Ideal.absNorm v.asIdeal ^ j) - t ∈ v.asIdeal := by
  haveI := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hNeA : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by
    rwa [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply])
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hcard : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hcard, FiniteField.pow_card_pow, sub_self]
/-- 改写后证明 valIdL v (-z) = valIdL v z。 -/ theorem valuationEqEq_6 (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : valIdL v (-z) = valIdL v z := by
  unfold valIdL
  rw [Ideal.span_singleton_neg]
/-- 选取 t 使 l - t * l' ∈ v.asIdeal ^ (valIdL v l' + 1)。 -/ theorem exliftA (v : HeightOneSpectrum (𝓞 F)) {l l' : 𝓞 F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (h : valIdL v l = valIdL v l') : ∃ t : 𝓞 F, l - t * l' ∈ v.asIdeal ^ (valIdL v l' + 1) := by
  have hJA : Ideal.span {l'} ⊔ v.asIdeal ^ (valIdL v l' + 1) ∣ v.asIdeal ^ (valIdL v l' + 1) := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, primrecAux_91⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime v.ne_bot v.isPrime) _).1 hJA
  rw [associated_iff_eq] at primrecAux_91
  have hiu : i ≤ valIdL v l' := by
    by_contra hc
    have hi' : i = valIdL v l' + 1 := by omega
    have h1 : Ideal.span {l'} ≤ v.asIdeal ^ (valIdL v l' + 1) := by
      rw [← hi', ← primrecAux_91]
      exact le_sup_left
    have := (orderIffIdeal v hl' _).1 (h1 (Ideal.mem_span_singleton_self l'))
    omega
  have hIdealEqBy_7 : l ∈ Ideal.span {l'} ⊔ v.asIdeal ^ (valIdL v l' + 1) := by
    rw [primrecAux_91]
    exact Ideal.pow_le_pow_right hiu ((orderIffIdeal v hl _).2 (by omega))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hIdealEqBy_7
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact ⟨t, by rw [← hyz, add_sub_cancel_left]; exact hz⟩
/-- 构造满足乘方条件的 c。 -/ theorem asIdealNeValEq (v : HeightOneSpectrum (𝓞 F)) (δ : ℕ) {l l' : 𝓞 F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (h : valIdL v l = valIdL v l') : ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ δ ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (δ + 1)) ∧ l - c * l' ≠ 0 ∧ valIdL v l' + 1 ≤ valIdL v (l - c * l') ∧ valIdL v (l - c * l') ≤ valIdL v l' + δ + 1 := by
  obtain ⟨t, ht⟩ := exliftA v hl hl' h
  have hq : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  have hN : ((Ideal.absNorm v.asIdeal ^ δ : ℕ) : 𝓞 F) ∈ v.asIdeal ^ δ := by
    push_cast
    exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) δ
  have inlInr : 0 < Ideal.absNorm v.asIdeal ^ δ := pow_pos hq δ
  have hs : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ∈ v.asIdeal ^ (valIdL v l' + 1) := by
    have h1 : (t ^ (Ideal.absNorm v.asIdeal ^ δ) - t) * l' ∈ v.asIdeal ^ (valIdL v l' + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (idealMemAsIdeal v t δ) ((orderIffIdeal v hl' _).2 le_rfl)
    have := Ideal.sub_mem _ ht h1
    rw [show l - t * l' - (t ^ (Ideal.absNorm v.asIdeal ^ δ) - t) * l' = l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' by ring] at this
    exact this
  obtain ⟨ϖ, hValueNeZero_16, hϖ⟩ := asIdealEqIdeal v
  -- 按条件 hc 是否成立分支。
  by_cases hc : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ∈ v.asIdeal ^ (valIdL v l' + δ + 2)
  · refine ⟨t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1), ⟨t, _, hN, inlInr, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left]
      exact (orderIffIdeal v (pow_ne_zero _ hValueNeZero_16) _).2 (by rw [orderEq_3 v hValueNeZero_16, hϖ, mul_one])
    · have hd0Aux : -(ϖ ^ (δ + 1) * l') ≠ 0 := neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hValueNeZero_16) hl')
      have subgroupZMod_3 : valIdL v (-(ϖ ^ (δ + 1) * l')) = valIdL v l' + δ + 1 := by
        rw [valuationEqEq_6, orderEq_2 v (pow_ne_zero _ hValueNeZero_16) hl', orderEq_3 v hValueNeZero_16, hϖ]
        ring
      have := valuationEqEqK v hd0Aux (z := l - (t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1)) * l') (by
        rw [subgroupZMod_3, show l - (t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1)) * l' - -(ϖ ^ (δ + 1) * l') =
          l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' by ring]
        exact hc)
      refine ⟨this.1, ?_, ?_⟩ <;> rw [this.2, subgroupZMod_3] <;> omega
  · have hNeA : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ≠ 0 := fun h0 => hc (h0 ▸ Submodule.zero_mem _)
    refine ⟨t ^ (Ideal.absNorm v.asIdeal ^ δ), ⟨t, _, hN, inlInr, by rw [sub_self]; exact Submodule.zero_mem _⟩, hNeA, (orderIffIdeal v hNeA _).1 hs, ?_⟩
    by_contra h2
    exact hc ((orderIffIdeal v hNeA _).2 (by omega))
/-- 给出 varLocalHeight (x - y) 的上界。 -/ theorem logBound_89 (x y : 𝓞 F) : varLocalHeight (x - y) ≤ Real.log 2 + max (varLocalHeight x) (varLocalHeight y) := by
  have h1 : house ((x - y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    push_cast
    unfold NumberField.house
    rw [map_sub]
    exact norm_sub_le _ _
  unfold varLocalHeight
  have hX : 1 ≤ max 1 (house (x : F)) := le_max_left _ _
  have hY : 1 ≤ max 1 (house (y : F)) := le_max_left _ _
  have hx' : house (x : F) ≤ max 1 (house (x : F)) := le_max_right _ _
  have hy' : house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
  rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h | h
  · have h2 : max 1 (house ((x - y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := max_le (by linarith) (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have h4 := Real.log_le_log (by positivity) h
    have := le_max_right (Real.log (max 1 (house (x : F)))) (Real.log (max 1 (house (y : F))))
    linarith
  · have h2 : max 1 (house ((x - y : 𝓞 F) : F)) ≤ 2 * max 1 (house (x : F)) := max_le (by linarith) (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have := le_max_left (Real.log (max 1 (house (x : F)))) (Real.log (max 1 (house (y : F))))
    linarith
end FactorialOrderCond_2
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M14390
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
namespace FactorialOrderCond_2
variable {F : Type} [Field F] [NumberField F]
variable {x : F} {θ : ℝ} {a b : 𝓞 F} {r : ℕ} {f : FrameTopSideSideData r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
/-- 给出 ∑ v ∈ S, (g v : ℝ) * eNNRealLeMetric v 的上界。 -/ theorem sumLeFinrank_2 (hB : ElimInrH x θ a b) {g : HeightOneSpectrum (𝓞 F) → ℕ}
    (hg : ∀ v ∈ S, g v ≤ 2 * valIdL v (a * b * (a + b))) : ∑ v ∈ S, (g v : ℝ) * eNNRealLeMetric v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have habc := logLeMax_2 h0
  have hl1Aux := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F (a * b) (a + b)).1
  have hl2Aux := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F a b).1
  obtain ⟨la, lb, lc, -⟩ := hB.le
  calc ∑ v ∈ S, (g v : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S, 2 * ((valIdL v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v) := by
        refine Finset.sum_le_sum fun v hvAux => ?_
        have h7 : (g v : ℝ) ≤ 2 * (valIdL v (a * b * (a + b)) : ℝ) := by exact_mod_cast hg v hvAux
        nlinarith [hENNRealGt v]
    _ = 2 * ∑ v ∈ S, (valIdL v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v := by rw [Finset.mul_sum]
    _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
        have := valuationEqLeLog h0 S
        nlinarith
/-- 选取 π 使 π ≠ 0。 -/ theorem subEqSubmSys2 (hP : NumFieldIdealCond) (hB : ElimInrH x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valIdL v (![a, b, a + b] f.fldE) = valIdL v (![b, a, a] f.fldE) + m v ∧
      SignVec f (m v) (multiplicityAsIdeal v) (y v)) : ∃ π : 𝓞 F, π ≠ 0 ∧ varLocalHeight π ≤ 7 * θ ∧ (∀ v ∈ S, valIdL v π = y v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealAux_15 F → π ∈ v.asIdeal ^ j := by
  have hθ := valueNonneg_50 hB
  obtain ⟨-, h0⟩ := hB.eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hByEq_16 := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).1
  choose ϖ hValueNeZero_16 hϖ using fun v : HeightOneSpectrum (𝓞 F) => asIdealEqIdeal v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : idealAux_15 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have hIdealEqPosOfNeZero_2 : 0 ≤ Real.log (Ideal.absNorm (idealAux_15 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * eNNRealLeMetric v + Real.log (Ideal.absNorm (idealAux_15 F)) = W :=
    ⟨_, rfl⟩
  have hPolyGtMap : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hENNRealGt v)) hIdealEqPosOfNeZero_2
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨z, hz0Aux, hCoeffMemS, hUnivEq_14, lastAux_7⟩ := hP F S (fun v => ϖ v ^ y v) (fun v => y v + 1) (idealAux_15 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  refine ⟨z, hz0Aux, ?_, fun v hvAux => ?_, hUnivEq_14⟩
  ·
    have hcR := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).2.1
    have real32 : 0 ≤ W / finrank ℚ F := div_nonneg hPolyGtMap hd.le
    have hBBd8 : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) := fun w => by
      simpa [map_one] using lastAux_7 w
    have h1 := logBound_46 (by nlinarith [Real.one_le_exp real32]) hBBd8
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp] at h1
    have hsum : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
      have habc := logLeMax_2 h0
      have hl1Aux := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F (a * b) (a + b)).1
      have hl2Aux := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F a b).1
      obtain ⟨la, lb, lc, -⟩ := hB.le
      calc ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S, 2 * ((valIdL v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v) := by
            refine Finset.sum_le_sum fun v hvAux => ?_
            obtain ⟨hmem, hm, -, -, hymImpl, -⟩ := hS v hvAux
            obtain ⟨-, -, -, -, hfsImpl⟩ := addNeHeightOneSpectrum hB f.fldE
            have h3 := mulLeValEq hB v
            have h4 : 1 ≤ valIdL v (a * b * (a + b)) := (orderIffIdeal v h0 1).1 (by rwa [pow_one])
            have h5 := hfsImpl v
            have h6Aux : y v + 1 ≤ 2 * valIdL v (a * b * (a + b)) := by
              rcases le_max_iff.1 hymImpl with h | h <;> omega
            have h7 : ((y v + 1 : ℕ) : ℝ) ≤ 2 * (valIdL v (a * b * (a + b)) : ℝ) := by exact_mod_cast h6Aux
            nlinarith [hENNRealGt v]
        _ = 2 * ∑ v ∈ S, (valIdL v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v := by rw [Finset.mul_sum]
        _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
            have := valuationEqLeLog h0 S
            nlinarith
    have diffExp := logLeFinrank_11 (F := F)
    have hWleAux : W / finrank ℚ F ≤ 6 * θ + 2 * logRootDiscr F := by
      rw [div_le_iff₀ hd, ← hW]
      nlinarith
    have hLogEq_234 : Real.log (finrankExp F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
      unfold finrankExp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_pow]
      push_cast
      ring
    have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have h6Aux : Real.log 3 + Real.log 2 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hfsImpl := hB.le.2.2.2
    unfold logFinrank_4 at hfsImpl
    push_cast at hfsImpl
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  ·
    have hc : ϖ v ^ y v ≠ 0 := pow_ne_zero _ (hValueNeZero_16 v)
    have ho : valIdL v (ϖ v ^ y v) = y v := by rw [orderEq_3 v (hValueNeZero_16 v), hϖ v, mul_one]
    have := valuationEqEqK v hc (by rw [ho]; exact hCoeffMemS v hvAux)
    rw [this.2, ho]
/-- 构造满足重数条件的 A。 -/ theorem logBd8 (hP : NumFieldIdealCond) (hB : ElimInrH x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valIdL v (![a, b, a + b] f.fldE) = valIdL v (![b, a, a] f.fldE) + m v ∧
      SignVec f (m v) (multiplicityAsIdeal v) (y v)) (hs : f.shift = true) : ∃ A : 𝓞 F, ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE ≠ 0 ∧
      varLocalHeight (![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE) ≤ 8 * θ ∧ varLocalHeight A ≤ 7 * θ ∧
      (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealAux_15 F → A ∈ v.asIdeal ^ j) ∧ ∀ v ∈ S, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ multiplicityAsIdeal v ∧ 0 < N ∧
          A - z ^ N ∈ v.asIdeal ^ (multiplicityAsIdeal v + 1)) ∧ valIdL v (![b, a, a] f.fldE) + 1 ≤ valIdL v (![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE) ∧
        valIdL v (![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE) ≤ valIdL v (![b, a, a] f.fldE) + multiplicityAsIdeal v + 1 := by
  have hθ := valueNonneg_50 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨hAlgNeZero, hValueNeZero_41, hPosLog_2, hFieldEq_13, -⟩ := addNeHeightOneSpectrum hB f.fldE
  rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, hv0Aux⟩
  · subst hS0
    refine ⟨0, by rwa [zero_mul, sub_zero], by rw [zero_mul, sub_zero]; linarith, by rw [valueEqZero_33]; linarith,
      fun v _ j _ => Submodule.zero_mem _, fun v hvAux => by simp at hvAux⟩
  have hloc : ∀ v ∈ S, valIdL v (![a, b, a + b] f.fldE) = valIdL v (![b, a, a] f.fldE) := fun v hvAux => by
    obtain ⟨-, hm, -, -, -, hsh⟩ := hS v hvAux
    simp only [hs, if_true] at hsh
    rw [hm, hsh.1, add_zero]
  have hex : ∀ v ∈ S, ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ multiplicityAsIdeal v ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (multiplicityAsIdeal v + 1)) ∧ ![a, b, a + b] f.fldE - c * ![b, a, a] f.fldE ≠ 0 ∧
      valIdL v (![b, a, a] f.fldE) + 1 ≤ valIdL v (![a, b, a + b] f.fldE - c * ![b, a, a] f.fldE) ∧
      valIdL v (![a, b, a + b] f.fldE - c * ![b, a, a] f.fldE) ≤ valIdL v (![b, a, a] f.fldE) + multiplicityAsIdeal v + 1 :=
    fun v hvAux => asIdealNeValEq v (multiplicityAsIdeal v) hAlgNeZero hValueNeZero_41 (hloc v hvAux)
  choose! c absNormEqZeroIff hcneImpl hc1 hc2Aux using hex
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hByEq_16 := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).1
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : idealAux_15 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have hIdealEqPosOfNeZero_2 : 0 ≤ Real.log (Ideal.absNorm (idealAux_15 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((multiplicityAsIdeal v + 2 : ℕ) : ℝ) * eNNRealLeMetric v +
      Real.log (Ideal.absNorm (idealAux_15 F)) = W := ⟨_, rfl⟩
  have hPolyGtMap : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hENNRealGt v)) hIdealEqPosOfNeZero_2
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨A, -, hASImpl, hIdeal_10, hInfMatrixDistinct⟩ := hP F S c (fun v => multiplicityAsIdeal v + 2) (idealAux_15 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  have hordAux : ∀ v ∈ S, ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE ≠ 0 ∧ valIdL v (![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE) =
        valIdL v (![a, b, a + b] f.fldE - c v * ![b, a, a] f.fldE) := fun v hvAux => by
    refine valuationEqEqK v (hcneImpl v hvAux) ?_
    have h1 : -((A - c v) * ![b, a, a] f.fldE) ∈ v.asIdeal ^ (multiplicityAsIdeal v + 2 + valIdL v (![b, a, a] f.fldE)) := by
      rw [Ideal.neg_mem_iff, pow_add]
      exact Ideal.mul_mem_mul (hASImpl v hvAux) ((orderIffIdeal v hValueNeZero_41 _).2 le_rfl)
    rw [show ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE - (![a, b, a + b] f.fldE - c v * ![b, a, a] f.fldE) = -((A - c v) * ![b, a, a] f.fldE) by ring]
    exact Ideal.pow_le_pow_right (by have := hc2Aux v hvAux; omega) h1
  have hcR := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).2.1
  have real32 : 0 ≤ W / finrank ℚ F := div_nonneg hPolyGtMap hd.le
  have hBBd8 : ∀ w : InfinitePlace F, w (A : F) ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) := fun w => by
    simpa [map_one] using hInfMatrixDistinct w
  have h1 := logBound_46 (by nlinarith [Real.one_le_exp real32]) hBBd8
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp] at h1
  have hsum := sumLeFinrank_2 (S := S) hB (g := fun v => multiplicityAsIdeal v + 2) fun v hvAux => by
    have h3 := mulLeValEq hB v
    have h4 : 1 ≤ valIdL v (a * b * (a + b)) := (orderIffIdeal v h0 1).1 (by rw [pow_one]; exact (hS v hvAux).1)
    omega
  beta_reduce at hsum
  have diffExp := logLeFinrank_11 (F := F)
  have hWleAux : W / finrank ℚ F ≤ 6 * θ + 2 * logRootDiscr F := by
    rw [div_le_iff₀ hd, ← hW]
    nlinarith
  have hLogEq_234 : Real.log (finrankExp F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
    unfold finrankExp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    ring
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h6Aux : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hfsImpl := hB.le.2.2.2
  unfold logFinrank_4 at hfsImpl
  push_cast at hfsImpl
  have hPowLeA_2 : varLocalHeight A ≤ 6 * θ + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * logRootDiscr F) := by
    linarith
  have finsuppSingle_53 : Real.log 2 + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * logRootDiscr F) ≤ θ := by
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  have hl2Aux : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have realAux_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨A, (hordAux v0 hv0Aux).1, ?_, by linarith, hIdeal_10, fun v hvAux => ⟨?_, ?_, ?_⟩⟩
  · have h7 := logBound_89 (![a, b, a + b] f.fldE) (A * ![b, a, a] f.fldE)
    have h8Aux := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F A (![b, a, a] f.fldE)).1
    have h9Aux := max_le_iff.2 (⟨by linarith, by linarith⟩ : varLocalHeight (![a, b, a + b] f.fldE) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * logRootDiscr F) ∧ varLocalHeight (A * ![b, a, a] f.fldE) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * logRootDiscr F))
    linarith
  · obtain ⟨z, N, hN, inlInr, hz⟩ := absNormEqZeroIff v hvAux
    refine ⟨z, N, hN, inlInr, ?_⟩
    rw [show A - z ^ N = (A - c v) + (c v - z ^ N) by ring]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (hASImpl v hvAux)) hz
  · rw [(hordAux v hvAux).2]
    exact hc1 v hvAux
  · rw [(hordAux v hvAux).2]
    exact hc2Aux v hvAux
/-- 构造满足重数条件的 n、E。 -/ theorem powStrictBound_28 (hP : NumFieldIdealCond) (hB : ElimInrH x θ a b) (hS1 : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal)
    {π L : 𝓞 F} (hπ : π ≠ 0) (hL0Aux : L ≠ 0)
    (hMulBound_43 : varLocalHeight π ≤ 7 * θ) (linearMapFstAdd : varLocalHeight L ≤ 8 * θ)
    (hordAux : ∀ v ∈ S, valIdL v (![b, a, a] f.fldE) + f.k * valIdL v π ≤ valIdL v L) : ∃ n E : 𝓞 F, n ≠ 0 ∧ E ≠ 0 ∧ n * L = π ^ f.k * (E * ![b, a, a] f.fldE) ∧
      varLocalHeight n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ varLocalHeight E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ (∀ v ∈ S, valIdL v n = multiplicityAsIdeal v + 1) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealAux_15 F → n ∈ v.asIdeal ^ j ∧ E ∈ v.asIdeal ^ j := by
  have hθ := valueNonneg_50 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨-, hValueNeZero_41, -, hFieldEq_13, -⟩ := addNeHeightOneSpectrum hB f.fldE
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hByEq_16 := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).1
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q, π ^ f.k * ![b, a, a] f.fldE = Q := ⟨_, rfl⟩
  have hAevalGtElim : Q ≠ 0 := hQEqAdd ▸ mul_ne_zero (pow_ne_zero _ hπ) hValueNeZero_41
  have logAux_156 : varLocalHeight Q ≤ (7 * f.k + 1) * θ := by
    have h1 := (Arithmetic.AllDegreesForm.FpDual.arithmeticAllDegreesForm_7 F (π ^ f.k) (![b, a, a] f.fldE)).1
    have h2 := powLeMul π f.k
    have h3 : (f.k : ℝ) * varLocalHeight π ≤ f.k * (7 * θ) := mul_le_mul_of_nonneg_left hMulBound_43 (by positivity)
    rw [← hQEqAdd]
    nlinarith
  choose ϖ hValueNeZero_16 hϖ using fun v : HeightOneSpectrum (𝓞 F) => asIdealEqIdeal v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hderivLift : idealAux_15 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hQs : Ideal.span {Q} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {Q} * idealAux_15 F ≠ ⊥ := mul_ne_zero hQs hderivLift
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((multiplicityAsIdeal v + 2 : ℕ) : ℝ) * eNNRealLeMetric v +
      Real.log (Ideal.absNorm (Ideal.span {Q} * idealAux_15 F)) + ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) = W := ⟨_, rfl⟩
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨n, hn0Aux, hnS, hExpEq_24, hlistAux⟩ := hP F S (fun v => ϖ v ^ (multiplicityAsIdeal v + 1)) (fun v => multiplicityAsIdeal v + 2)
    (Ideal.span {Q} * idealAux_15 F) ((L : F) / Q) (W / finrank ℚ F) hI (by rw [hν, ← hW])
  have hon : ∀ v ∈ S, valIdL v n = multiplicityAsIdeal v + 1 := fun v hvAux => by
    have hc : ϖ v ^ (multiplicityAsIdeal v + 1) ≠ 0 := pow_ne_zero _ (hValueNeZero_16 v)
    have ho : valIdL v (ϖ v ^ (multiplicityAsIdeal v + 1)) = multiplicityAsIdeal v + 1 := by rw [orderEq_3 v (hValueNeZero_16 v), hϖ v, mul_one]
    have := valuationEqEqK v hc (by rw [ho]; exact hnS v hvAux)
    rw [this.2, ho]
  have hValEqEq_49 : ∀ v, valIdL v Q = f.k * valIdL v π + valIdL v (![b, a, a] f.fldE) := fun v => by
    rw [← hQEqAdd, orderEq_2 v (pow_ne_zero _ hπ) hValueNeZero_41, orderEq_3 v hπ]
  have hNLeQ : ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealAux_15 F → n ∈ v.asIdeal ^ (valIdL v Q + j) := fun v hvAux j hj =>
    hExpEq_24 v hvAux _ (by rw [pow_add]; exact mul_dvd_mul (pow_multiplicity_dvd _ _) hj)
  have hdivAux : Q ∣ n * L := xDvdZ hAevalGtElim (mul_ne_zero hn0Aux hL0Aux) fun v => by
    rw [orderEq_2 v hn0Aux hL0Aux]
    by_cases hvAux : v ∈ S
    · rw [hValEqEq_49 v, hon v hvAux]
      have := hordAux v hvAux
      omega
    · have := (orderIffIdeal v hn0Aux _).1 (hNLeQ v hvAux 0 (by simp))
      omega
  obtain ⟨E, hE⟩ := hdivAux
  have hE0 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero hn0Aux hL0Aux hE
  have hEF : ((E : 𝓞 F) : F) = (n : F) * ((L : F) / Q) := by
    have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hAevalGtElim
    have := congrArg (fun t : 𝓞 F => (t : F)) hE
    simp only [map_mul] at this
    rw [mul_div_assoc', eq_div_iff hQF]
    linear_combination -this
  have hcR := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).2.1
  have hPolyGtMap : 0 ≤ W := by
    rw [← hW]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hENNRealGt v))
      (Real.log_nonneg ?_)) (Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.posLog_nonneg))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI)
  have hWleAux : W / finrank ℚ F ≤ (7 * f.k + 15) * θ + 2 * logRootDiscr F := by
    have h1 := sumLeFinrank_2 (S := S) hB (g := fun v => multiplicityAsIdeal v + 2) fun v hvAux => by
      have h3 := mulLeValEq hB v
      have h4 : 1 ≤ valIdL v (a * b * (a + b)) := (orderIffIdeal v h0 1).1 (by rw [pow_one]; exact hS1 v hvAux)
      omega
    beta_reduce at h1
    have h2 := infinitePlaceLeFinrank_6 (L := L) hAevalGtElim
    have h3 := logLeFinrank_11 (F := F)
    have idealAbsNorm_17 : 0 < Ideal.absNorm (Ideal.span {Q}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have hNlt : 0 < Ideal.absNorm (idealAux_15 F) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h5 : (finrank ℚ F : ℝ) * (varLocalHeight L + varLocalHeight Q) ≤ finrank ℚ F * ((7 * f.k + 9) * θ) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [div_le_iff₀ hd, ← hW, map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have real32 : 0 ≤ W / finrank ℚ F := div_nonneg hPolyGtMap hd.le
  have htLeRk : ∀ w : InfinitePlace F, w (n : F) ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) ∧
      w (E : F) ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) := fun w => by
    have h := hlistAux w
    have hw0 : 0 ≤ w (n : F) := apply_nonneg w _
    have hm1 := le_max_left 1 (w ((L : F) / Q))
    have hm2Aux := le_max_right 1 (w ((L : F) / Q))
    constructor
    · nlinarith
    · rw [hEF, map_mul]
      nlinarith
  have hcR := (Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F).2.1
  have hLogEq_234 : Real.log (finrankExp F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
    unfold finrankExp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    ring
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h6Aux : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hfsImpl := hB.le.2.2.2
  unfold logFinrank_4 at hfsImpl
  push_cast at hfsImpl
  have hAlgebraMapEqBy_15 : 0 ≤ (f.k : ℝ) * θ := by positivity
  have hB1 : 1 ≤ 3 * finrankExp F * Real.exp (W / finrank ℚ F) := by nlinarith [Real.one_le_exp real32]
  have hLogEq_5 : Real.log (3 * finrankExp F * Real.exp (W / finrank ℚ F)) = Real.log 3 + Real.log (finrankExp F) + W / finrank ℚ F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have hsn := logBound_46 hB1 fun w => (htLeRk w).1
  have insertAux_7 := logBound_46 hB1 fun w => (htLeRk w).2
  rw [hLogEq_5] at hsn insertAux_7
  refine ⟨n, E, hn0Aux, hE0, by rw [hE, ← hQEqAdd]; ring, ?_, ?_, hon, fun v hvAux j hj => ⟨?_, ?_⟩⟩
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (hNLeQ v hvAux j hj)
  · have h1 := (orderIffIdeal v hn0Aux _).1 (hNLeQ v hvAux j hj)
    have h2 := congrArg (valIdL v) hE
    rw [orderEq_2 v hn0Aux hL0Aux, orderEq_2 v hAevalGtElim hE0] at h2
    exact (orderIffIdeal v hE0 _).2 (by omega)
/-- 构造满足重数条件的 π、A、n、E、L。 -/
theorem zModEq_25 (hR : ArithAllDegreesFormCond_7) (hT : KaehlerDifferentialCond) (hL : NumFieldHeightOneSpectrum_11) (hP : NumFieldIdealCond) {x : F} {θ : ℝ}
    {a b : 𝓞 F} {r : ℕ} {f : FrameTopSideSideData r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
    (hB : ElimInrH x θ a b) (hf : f.isLeft)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valIdL v (![a, b, a + b] f.fldE) = valIdL v (![b, a, a] f.fldE) + m v ∧
      SignVec f (m v) (multiplicityAsIdeal v) (y v)) : ∃ π A n E L : 𝓞 F, π ≠ 0 ∧ n ≠ 0 ∧ E ≠ 0 ∧ L ≠ 0 ∧
      L = (if f.shift then ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE else ![a, b, a + b] f.fldE) ∧
      (f.shift = false → A = 0) ∧ n * L = π ^ f.k * (E * ![b, a, a] f.fldE) ∧
      varLocalHeight π ≤ 7 * θ ∧ varLocalHeight E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ varLocalHeight n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ varLocalHeight A ≤ 7 * θ ∧
      varLocalHeight L ≤ ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ RedBaseCond 2 (π ^ f.e) ∧ RedBaseCond 2 E ∧ RedBaseCond 2 n ∧ RedBaseCond 2 A ∧
      ∀ v ∈ S, valIdL v π = y v ∧ valIdL v n = multiplicityAsIdeal v + 1 ∧ (f.shift = true → valIdL v (![b, a, a] f.fldE) + 1 ≤ valIdL v L ∧
          valIdL v L ≤ valIdL v (![b, a, a] f.fldE) + multiplicityAsIdeal v + 1) := by
  have hθ := valueNonneg_50 hB
  obtain ⟨hAlgNeZero, hValueNeZero_41, hPosLog_2, hFieldEq_13, -⟩ := addNeHeightOneSpectrum hB f.fldE
  obtain ⟨π, hπ, hMulBound_43, hAbsNormEqZeroIff_2, hAbsNormEqZeroIff_3⟩ := subEqSubmSys2 hP hB hS
  obtain ⟨A, hA0Aux, hIndexNeSubgroup, linearMapFstAdd, sAImpl, specA, basisAux_18⟩ : ∃ A : 𝓞 F, (f.shift = false → A = 0) ∧
      (if f.shift then ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE else ![a, b, a + b] f.fldE) ≠ 0 ∧
      varLocalHeight (if f.shift then ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE else ![a, b, a + b] f.fldE) ≤
        ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ varLocalHeight A ≤ 7 * θ ∧ RedBaseCond 2 A ∧ ∀ v ∈ S, f.shift = true → valIdL v (![b, a, a] f.fldE) + 1 ≤
          valIdL v (if f.shift then ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE else ![a, b, a + b] f.fldE) ∧
        valIdL v (if f.shift then ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE else ![a, b, a + b] f.fldE) ≤
          valIdL v (![b, a, a] f.fldE) + multiplicityAsIdeal v + 1 := by
    cases hs : f.shift
    · refine ⟨0, fun _ => rfl, by simpa using hAlgNeZero, by simpa using hPosLog_2, by rw [valueEqZero_33]; linarith,
        by simpa using (hR (𝓞 F) 2).1 0, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := logBd8 hP hB hS hs
      refine ⟨A, fun h => absurd h (by simp), by simpa using h1, by simpa using h2, h3, ?_, fun v hvAux _ => by simpa using (h5 v hvAux).2⟩
      refine differentIdealAux hT hL A fun v e hd _ => ?_
      by_cases hvAux : v ∈ S
      · obtain ⟨z, N, hN, inlInr, hz⟩ := (h5 v hvAux).1
        have he := eLeAdd_3 v e hd
        exact ⟨z, N, Ideal.pow_le_pow_right (by omega) hN, inlInr, Ideal.pow_le_pow_right he hz⟩
      · obtain ⟨N, hN, inlInr⟩ := asIdealLtN v (e - 1)
        exact ⟨0, N, hN, inlInr, by rw [zero_pow inlInr.ne', sub_zero]; exact h4 v hvAux e hd⟩
  have hordS : ∀ v ∈ S, valIdL v (![b, a, a] f.fldE) + f.k * valIdL v π ≤
      valIdL v (if f.shift then ![a, b, a + b] f.fldE - A * ![b, a, a] f.fldE else ![a, b, a + b] f.fldE) := by
    intro v hvAux
    obtain ⟨-, hm, -, -, -, hsh⟩ := hS v hvAux
    rw [hAbsNormEqZeroIff_2 v hvAux]
    cases hs : f.shift
    · simp only [hs, Bool.false_eq_true, if_false] at hsh ⊢
      rw [hm]
      generalize f.k * y v = Q at hsh ⊢
      omega
    · simp only [hs, if_true] at hsh
      obtain ⟨-, -, hk, hy⟩ := hsh
      rw [hk, hy]
      have := (basisAux_18 v hvAux hs).1
      simp only [hs, if_true] at this ⊢
      omega
  have h8Aux : ((if f.shift then 8 else 1 : ℕ) : ℝ) ≤ 8 := by split_ifs <;> norm_num
  obtain ⟨n, E, hn, hE, hrel, isUnitEqMul, toNNRealAux, on, hToNNReal_21⟩ :=
    powStrictBound_28 hP hB (fun v hvAux => (hS v hvAux).1) hπ hIndexNeSubgroup hMulBound_43 (le_trans linearMapFstAdd (mul_le_mul_of_nonneg_right h8Aux hθ)) hordS
  have he1 := valuePos_160 f
  refine ⟨π, A, n, E, _, hπ, hn, hE, hIndexNeSubgroup, rfl, hA0Aux, hrel, hMulBound_43, toNNRealAux, isUnitEqMul, sAImpl, linearMapFstAdd, ?_, ?_, ?_, specA,
    fun v hvAux => ⟨hAbsNormEqZeroIff_2 v hvAux, on v hvAux, basisAux_18 v hvAux⟩⟩
  · refine idealAbsNorm_9 hT hL _ fun v e hd _ => ?_
    by_cases hvAux : v ∈ S
    · have he := eLeAdd_3 v e hd
      obtain ⟨-, -, -, hValueNonneg_46, -⟩ := hS v hvAux
      refine (orderIffIdeal v (pow_ne_zero _ hπ) e).2 ?_
      rw [orderEq_3 v hπ, hAbsNormEqZeroIff_2 v hvAux]
      omega
    · exact Ideal.pow_mem_of_mem _ (hAbsNormEqZeroIff_3 v hvAux e hd) _ he1
  · refine idealAbsNorm_9 hT hL _ fun v e hd _ => ?_
    by_cases hvAux : v ∈ S
    · have he := eLeAdd_3 v e hd
      have h1 := hordS v hvAux
      have h2 := congrArg (valIdL v) hrel
      rw [orderEq_2 v hn hIndexNeSubgroup, orderEq_2 v (pow_ne_zero _ hπ) (mul_ne_zero hE hValueNeZero_41), orderEq_3 v hπ,
        orderEq_2 v hE hValueNeZero_41, on v hvAux] at h2
      refine (orderIffIdeal v hE e).2 ?_
      generalize f.k * valIdL v π = Q at h1 h2
      omega
    · exact (hToNNReal_21 v hvAux e hd).2
  · refine idealAbsNorm_9 hT hL _ fun v e hd _ => ?_
    by_cases hvAux : v ∈ S
    · have he := eLeAdd_3 v e hd
      refine (orderIffIdeal v hn e).2 ?_
      rw [on v hvAux]
      exact he
    · exact (hToNNReal_21 v hvAux e hd).1
end FactorialOrderCond_2
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M85508
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
namespace FactorialOrderCond_2
variable {F : Type} [Field F] [NumberField F]
/-- 按是否平移区分两组重数关系，分别控制六个坐标的加权关系及其和。 -/
theorem logBound_704 {r : ℕ} (f : FrameTopSideSideData r) {m δ y u w isBigOA realAux_172 : ℕ} (elimSym_2 : SignVec f m δ y) (o : Fin 6 → ℝ)
    (ho : o = ![((u + m : ℕ) : ℝ), (u : ℝ), (w : ℝ), ((f.e * y : ℕ) : ℝ), (isBigOA : ℝ), ((δ + 1 : ℕ) : ℝ)])
    (habc : 2 * u + m ≤ realAux_172) (hOneBound_68 : 1 ≤ realAux_172) (hMulBound_69 : 3 * δ ≤ realAux_172)
    (hL : if f.shift then u + 1 ≤ w ∧ w ≤ u + δ + 1 ∧ isBigOA + u = δ + w
      else w = u + m ∧ isBigOA + f.k * y = δ + 1 + m) :
    f.LeastShiftRelSymbolData o (o 0 + o 1 - logA f m δ y) ∧ ∑ s, o s ≤ 6 * (realAux_172 : ℝ) + 3 * (logA f m δ y : ℝ) := by
  subst ho
  obtain ⟨-, hValueNonneg_46, -, hsh⟩ := elimSym_2
  unfold logA
  cases hs : f.shift
  · simp only [hs, Bool.false_eq_true, if_false] at hsh hL ⊢
    obtain ⟨rfl, hE⟩ := hL
    obtain ⟨Q, hQ⟩ : ∃ Q, f.k * y = Q := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, f.e * y = P := ⟨_, rfl⟩
    have hrel : (f.k : ℝ) * P = f.e * Q := by rw [← hP, ← hQ]; push_cast; ring
    rw [hQ] at hsh hE ⊢
    rw [hP] at hValueNonneg_46 ⊢
    have hPl : (P : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hNormLeMul : (isBigOA : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast (by omega : isBigOA ≤ max P (δ + 1 + m - Q))
    have hd : ((δ : ℝ) + 1) ≤ P := by exact_mod_cast hValueNonneg_46
    have hEImpl : (isBigOA : ℝ) + Q = δ + 1 + m := by exact_mod_cast hE
    have hPowNeZeroEq : (2 * u + m : ℝ) ≤ realAux_172 := by exact_mod_cast habc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp [hs]
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination -(f.e : ℝ) * hEImpl - hrel
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast at hPl hNormLeMul ⊢
      refine ⟨by linarith, by linarith, by linarith, by simp [hs]⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_zero]
      push_cast at hPl hNormLeMul ⊢
      linarith
  · simp only [hs, if_true] at hsh hL ⊢
    obtain ⟨rfl, he, hk, rfl⟩ := hsh
    obtain ⟨hw1, hw2Aux, hE⟩ := hL
    have hw1Impl : (u : ℝ) + 1 ≤ w := by exact_mod_cast hw1
    have hw2Impl_2 : (w : ℝ) ≤ u + δ + 1 := by exact_mod_cast hw2Aux
    have hEImpl : (isBigOA : ℝ) + u = δ + w := by exact_mod_cast hE
    have hPowNeZeroEq : (2 * u : ℝ) ≤ realAux_172 := by exact_mod_cast (by omega : 2 * u ≤ realAux_172)
    have hfin : (3 * u + 2 * δ + 4 : ℝ) ≤ 6 * realAux_172 := by exact_mod_cast (by omega : 3 * u + 2 * δ + 4 ≤ 6 * realAux_172)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact ⟨by simp, by linarith, by simp [hs]⟩
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he, hk]
      push_cast
      linear_combination -((δ : ℝ) + 1) * hEImpl
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he]
      push_cast
      refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_zero]
      rw [he]
      push_cast
      linarith
end FactorialOrderCond_2
open FactorialOrderCond_2 in
/-- 将同余构造给出的辅助整数代入六个多项式，再按重数关系核对有限位条件。 -/ theorem hLdefSubmodZMod : FactorialOrderCond_2 := by
  intro hR hT hL hP F _ _ x θ a b r f S m y hB hf hS
  obtain ⟨π, A, n, E, L, hπ, hn, hE, hL0Aux, hLdef, hA0Aux, hrel, hMulBound_43, toNNRealAux, isUnitEqMul, sAImpl, linearMapFstAdd, submoduleZMod_11, submoduleZMod, fn, specA, hordAux⟩ :=
    zModEq_25 hR hT hL hP hB hf hS
  obtain ⟨hAlgNeZero, hValueNeZero_41, hPosLog_2, hFieldEq_13, hsum⟩ := addNeHeightOneSpectrum hB f.fldE
  have hθ := valueNonneg_50 hB
  have hw : f.expBd = ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7] := by
    rcases f with f | f
    · rfl
    · simp at hf
  refine ⟨![π ^ f.e, E, n, 1, A], ?_⟩
  have hfst : aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) f.computableGt = ![a, b, a + b] f.fldE := by
    unfold FrameTopSideSideData.computableGt; generalize f.fldE = j; fin_cases j <;> simp [elimValueValue]
  have hsnd : aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) f.snd = ![b, a, a] f.fldE := by
    unfold FrameTopSideSideData.snd; generalize f.fldE = j; fin_cases j <;> simp [elimValueValue]
  have hMulEqAlgebraMap : ∀ i, aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) (f.szZMod i) = ![π ^ f.e, E, n, 1, A] i :=
    fun i => by simp [FrameTopSideSideData.szZMod, elimValueValue]
  have hunit : aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) f.mvPE = 1 := by
    unfold FrameTopSideSideData.mvPE; split_ifs <;> simp [hMulEqAlgebraMap]
  have htop : aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) f.top = L := by
    unfold FrameTopSideSideData.top; rw [hLdef]; split_ifs <;> simp [hMulEqAlgebraMap, hfst, hsnd]
  have hform : ∀ s, aeval (elimValueValue a b ![π ^ f.e, E, n, 1, A]) (f.natDeg s) = ![![a, b, a + b] f.fldE, ![b, a, a] f.fldE, L, π ^ f.e, E, n] s := by
    intro s; fin_cases s <;> simp [FrameTopSideSideData.natDeg, hfst, hsnd, htop, hMulEqAlgebraMap]
  have sY : varLocalHeight (π ^ f.e) ≤ ((7 * f.e : ℕ) : ℝ) * θ := by
    calc varLocalHeight (π ^ f.e) ≤ f.e * varLocalHeight π := powLeMul _ _
      _ ≤ f.e * (7 * θ) := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨⟨⟨by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hw]
    fin_cases i
    · exact ⟨submoduleZMod_11, sY⟩
    · exact ⟨submoduleZMod, toNNRealAux⟩
    · exact ⟨fn, isUnitEqMul⟩
    · refine ⟨by simpa using (hR (𝓞 F) 2).1 1, ?_⟩
      simpa [endAux_5] using (by linarith : (0 : ℝ) ≤ 7 * θ)
    · exact ⟨specA, by simpa using sAImpl⟩
  · simp only [FrameTopSideSideData.factorizationRelation, map_sub, map_pow, map_mul, hMulEqAlgebraMap, htop, hunit, hsnd]
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [sub_eq_zero, hrel]
    ring
  · intro s
    rw [hform]
    fin_cases s
    · exact ⟨hAlgNeZero, by simpa [FrameTopSideSideData.inlAux_13] using hPosLog_2⟩
    · exact ⟨hValueNeZero_41, by simpa [FrameTopSideSideData.inlAux_13] using hFieldEq_13⟩
    · exact ⟨hL0Aux, by simpa [FrameTopSideSideData.inlAux_13] using linearMapFstAdd⟩
    · refine ⟨pow_ne_zero _ hπ, ?_⟩
      simp only [FrameTopSideSideData.inlAux_13, hw]
      simpa using sY
    · refine ⟨hE, ?_⟩
      simp only [FrameTopSideSideData.inlAux_13, hw]
      simpa using toNNRealAux
    · refine ⟨hn, ?_⟩
      simp only [FrameTopSideSideData.inlAux_13, hw]
      simpa using isUnitEqMul
  · intro v hvAux
    obtain ⟨hConsVal, hm, elimSym_2⟩ := hS v hvAux
    obtain ⟨hValLtOne, hValLeOne, basisAux_18⟩ := hordAux v hvAux
    have hpo : valuationEqAeval f a b ![π ^ f.e, E, n, 1, A] v =
        ![((valIdL v (![b, a, a] f.fldE) + m v : ℕ) : ℝ), (valIdL v (![b, a, a] f.fldE) : ℝ), (valIdL v L : ℝ),
          ((f.e * y v : ℕ) : ℝ), (valIdL v E : ℝ), ((multiplicityAsIdeal v + 1 : ℕ) : ℝ)] := by
      funext s
      unfold valuationEqAeval
      rw [hform]
      fin_cases s <;> simp [hm, orderEq_3 v hπ, hValLtOne, hValLeOne]
    have hDerivation_5 : valIdL v n + valIdL v L = f.k * valIdL v π + (valIdL v E + valIdL v (![b, a, a] f.fldE)) := by
      have := congrArg (valIdL v) hrel
      rwa [orderEq_2 v hn hL0Aux, orderEq_2 v (pow_ne_zero _ hπ) (mul_ne_zero hE hValueNeZero_41), orderEq_3 v hπ, orderEq_2 v hE hValueNeZero_41] at this
    have hOneBound_68 : 1 ≤ valIdL v (a * b * (a + b)) := (orderIffIdeal v hB.eq.2 1).1 (by rwa [pow_one])
    refine logBound_704 f elimSym_2 _ hpo ?_ hOneBound_68 (mulLeValEq hB v) ?_
    · have := hsum v
      rw [hm] at this
      omega
    · obtain ⟨-, -, -, hsh⟩ := elimSym_2
      cases hs : f.shift
      · simp only [hs, Bool.false_eq_true, if_false] at hLdef hsh ⊢
        subst hLdef
        rw [hm, hValLtOne, hValLeOne] at hDerivation_5
        refine ⟨hm, ?_⟩
        generalize f.k * y v = Q at hDerivation_5 ⊢
        omega
      · simp only [hs, if_true] at hsh ⊢
        obtain ⟨-, -, hk, hy⟩ := hsh
        rw [hValLtOne, hValLeOne, hk, hy] at hDerivation_5
        obtain ⟨h1, h2⟩ := basisAux_18 hs
        exact ⟨h1, h2, by omega⟩
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M80493
open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
namespace FactorialOrderCond
variable {F : Type} [Field F] [NumberField F]
section DualDualConeCondFreeRingData
variable {r : ℕ}
/-- 改写后证明 RedBaseCond 2 x。 -/
theorem idealAbsNorm_9 (h2 : KaehlerDifferentialCond) (hloc : NumFieldHeightOneSpectrum_11) {x : 𝓞 F} (hx : x ∈ idealAux_15 F) : RedBaseCond 2 x := by
  refine h2 _ x (hloc F x fun v e he _ => ?_)
  have hvAux : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine ⟨0, Ideal.absNorm v.asIdeal ^ (e - 1), ?_, Nat.pos_of_ne_zero (pow_ne_zero _ hvAux), ?_⟩
  · push_cast; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  · rw [zero_pow (pow_ne_zero _ hvAux), sub_zero]; exact Ideal.le_of_dvd he hx
/-- 化简后得到 varLocalHeight (1 : 𝓞 F) = 0。 -/ theorem endAux_5 : varLocalHeight (1 : 𝓞 F) = 0 := by
  simp [varLocalHeight, house_eq_sup']
/-- 给出 varLocalHeight (x * y) 的上界。 -/
theorem mulLeAdd_4 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := (FpDual.arithmeticAllDegreesForm_7 F x y).1
/-- 给出 varLocalHeight (x ^ n) 的上界。 -/ theorem powEqMul_9 (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [endAux_5]
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [mulLeAdd_4 (x ^ n) x]
/-- 给出 varLocalHeight (∏ i ∈ s, g i) 的上界。 -/
theorem prodEqSum_9 (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) : varLocalHeight (∏ i ∈ s, g i) ≤ ∑ i ∈ s, varLocalHeight (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [endAux_5]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    linarith [mulLeAdd_4 (g i) (∏ i ∈ s, g i)]
/-- 改写后证明 valIdL v (x * y) = valIdL v x + valIdL v y。 -/ theorem orderEq_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valIdL v (x * y) = valIdL v x + valIdL v y := by
  unfold valIdL
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy
/-- 改写后证明 valIdL v (1 : 𝓞 F) = 0。 -/ theorem valuationEqIffExp (v : HeightOneSpectrum (𝓞 F)) : valIdL v (1 : 𝓞 F) = 0 := by
  unfold valIdL; rw [Ideal.span_singleton_one]
  have hnuImpl : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit hnuImpl (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))
/-- 用归纳法证明 valIdL v (x ^ n) = n * valIdL v x。 -/
theorem orderEq_3 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : valIdL v (x ^ n) = n * valIdL v x := by
  induction n with
  | zero => simp [valuationEqIffExp]
  | succ n ih => rw [pow_succ, orderEq_2 v (pow_ne_zero _ hx) hx, ih]; ring
/-- 求出 valIdL v (∏ i ∈ s, g i) 的等价表达式。 -/ theorem cardGt_6 (v : HeightOneSpectrum (𝓞 F)) (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) (hg : ∀ i, g i ≠ 0) :
    valIdL v (∏ i ∈ s, g i) = ∑ i ∈ s, valIdL v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [valuationEqIffExp]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, orderEq_2 v (hg i) (Finset.prod_ne_zero_iff.2 fun j _ => hg j), ih]
/-- 改写后证明 x ∈ v.asIdeal ^ n。 -/ theorem xMemAsIdeal (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ valIdL v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h
/-- 化简后得到 f.e 非零。 -/ theorem valNeZero3 (f : FrameTopSideSideData r) : f.e ≠ 0 := by
  rcases f with f | f <;> simp [FrameTopSideSideData.e]
/-- 以 Sum.map id fun x => (f, x.2) 定义此量。 -/ def gEqInl (f : FrameTopSideSideData r) : IhCases r → IhCases r := Sum.map id fun x => (f, x.2)
/-- 化简后得到 rename (gEqInl f) (f.szZMod i) = f.szZMod i。 -/
theorem renameEqSizeZMod (f : FrameTopSideSideData r) (i : Fin 5) : rename (gEqInl f) (f.szZMod i) = f.szZMod i := by
  simp [FrameTopSideSideData.szZMod, gEqInl]
/-- 求出 rename (gEqInl f) f.computableGt 的等价表达式。 -/
theorem renameEqComputableGt (f : FrameTopSideSideData r) : rename (gEqInl f) f.computableGt = f.computableGt := by
  unfold FrameTopSideSideData.computableGt; generalize f.fldE = j; fin_cases j <;> simp [gEqInl]
/-- 化简后得到 rename (gEqInl f) f.snd = f.snd。 -/ theorem renameEq_38 (f : FrameTopSideSideData r) : rename (gEqInl f) f.snd = f.snd := by
  unfold FrameTopSideSideData.snd; generalize f.fldE = j; fin_cases j <;> simp [gEqInl]
/-- 分情况证明 rename (gEqInl f) f.mvPE = f.mvPE。 -/ theorem renameEq_29 (f : FrameTopSideSideData r) : rename (gEqInl f) f.mvPE = f.mvPE := by
  unfold FrameTopSideSideData.mvPE; split_ifs <;> simp [renameEqSizeZMod]
/-- 分情况证明 rename (gEqInl f) f.top = f.top。 -/ theorem renameEqTop (f : FrameTopSideSideData r) : rename (gEqInl f) f.top = f.top := by
  unfold FrameTopSideSideData.top; split_ifs <;> simp [renameEqSizeZMod, renameEqComputableGt, renameEq_38]
/-- 求出 rename (gEqInl f) f.factorizationRelation 的等价表达式。 -/
theorem renameEq_20 (f : FrameTopSideSideData r) : rename (gEqInl f) f.factorizationRelation = f.factorizationRelation := by
  simp [FrameTopSideSideData.factorizationRelation, renameEqSizeZMod, renameEqTop, renameEq_29, renameEq_38]
/-- 化简后得到 rename (gEqInl f) (f.natDeg s) = f.natDeg s。 -/
theorem renameEq_17 (f : FrameTopSideSideData r) (s : Fin 6) : rename (gEqInl f) (f.natDeg s) = f.natDeg s := by
  fin_cases s <;> simp [FrameTopSideSideData.natDeg, renameEqSizeZMod, renameEqTop, renameEqComputableGt, renameEq_38]
/-- 化简后得到 rename (gEqInl f) f.lead = f.lead。 -/ theorem renameEqLead (f : FrameTopSideSideData r) : rename (gEqInl f) f.lead = f.lead := by
  simp [FrameTopSideSideData.lead, renameEqSizeZMod, renameEqTop, renameEq_29]
/-- 借助整数运算证明 exSubalgAlgIndep r 为正。 -/ theorem valuePos_73 (r : ℕ) (hr : 1 ≤ r) : 0 < exSubalgAlgIndep r := by unfold exSubalgAlgIndep; omega
/-- 给出 50 * exSubalgAlgIndep r * symbolAux r 的上界。 -/ theorem expIff (r : ℕ) (hr : 1 ≤ r) : 50 * exSubalgAlgIndep r * symbolAux r ≤ numberFieldAbcStatement r := by
  unfold numberFieldAbcStatement
  have h1 : 50 ≤ exSubalgAlgIndep r * symbolAux r := by
    unfold exSubalgAlgIndep symbolAux; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 50 * exSubalgAlgIndep r * symbolAux r = 50 * (exSubalgAlgIndep r * symbolAux r) := by ring
    _ ≤ (exSubalgAlgIndep r * symbolAux r + 1) ^ 2 := by nlinarith
    _ ≤ (exSubalgAlgIndep r * symbolAux r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
/-- 给出 exSubalgAlgIndep r * symbolAux r + 1 的上界。 -/
theorem addBound_105 (r : ℕ) (hr : 1 ≤ r) : exSubalgAlgIndep r * symbolAux r + 1 ≤ numberFieldAbcStatement r := by
  unfold numberFieldAbcStatement; exact Nat.le_self_pow (by norm_num) _
/-- 用多项式估计证明 250000 * r + 1 ≤ numberFieldAbcStatement r。 -/ theorem topLePow (r : ℕ) (hr : 1 ≤ r) : 250000 * r + 1 ≤ numberFieldAbcStatement r := by
  have := addBound_105 r hr
  have h8Aux : 8 ≤ symbolAux r := by unfold symbolAux; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  unfold exSubalgAlgIndep at this; nlinarith
/-- 给出 3 * exSubalgAlgIndep r * symbolAux r + 12 的上界。 -/
theorem coeffLeCard (r : ℕ) (hr : 1 ≤ r) : 3 * exSubalgAlgIndep r * symbolAux r + 12 ≤ numberFieldAbcStatement r := by
  unfold numberFieldAbcStatement
  have h1 : 50 ≤ exSubalgAlgIndep r * symbolAux r := by
    unfold exSubalgAlgIndep symbolAux; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 3 * exSubalgAlgIndep r * symbolAux r + 12 = 3 * (exSubalgAlgIndep r * symbolAux r) + 12 := by ring
    _ ≤ (exSubalgAlgIndep r * symbolAux r + 1) ^ 2 := by nlinarith
    _ ≤ (exSubalgAlgIndep r * symbolAux r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
/-- 用多项式估计证明 f.e < numberFieldAbcStatement r。 -/ theorem addLeLog (r : ℕ) (hr : 1 ≤ r) (f : FrameTopSideSideData r) : f.e < numberFieldAbcStatement r := by
  have hD : r ^ 2 ≤ exSubalgAlgIndep r * symbolAux r := by
    unfold exSubalgAlgIndep symbolAux; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  have := addBound_105 r hr
  have he : f.e ≤ r ^ 2 := by
    rcases f with ⟨_, _, i, _⟩ | j
    · simp only [FrameTopSideSideData.e, Sum.elim_inl]; exact i.isLt
    · simp only [FrameTopSideSideData.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
  omega
end DualDualConeCondFreeRingData
/-- 给出 top 的逐点定义。 -/ def top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => valIdL v (![a, b, a + b] i)) Finset.univ_nonempty).choose
/-- 给出 valIdL v (![a, b, a + b] i) 的上界。 -/ theorem coeffLeTop (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (i : Fin 3) :
    valIdL v (![a, b, a + b] i) ≤ valIdL v (![a, b, a + b] (top a b v)) :=
  (Finset.univ.exists_max_image (fun i => valIdL v (![a, b, a + b] i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)
/-- 给出 low 的逐点定义。 -/ def low (a b : 𝓞 F) (v : InfinitePlace F) : Fin 3 :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose
/-- 以 v ((![a, b, a + b] i : 𝓞 F) : F) 为上界。 -/ theorem lowBd (a b : 𝓞 F) (v : InfinitePlace F) (i : Fin 3) :
    v ((![a, b, a + b] (low a b v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F) :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)
/-- 用和定义 intCoeff。 -/ def intCoeff (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  valIdL v (![a, b, a + b] (top a b v)) - valIdL v (![b, a, a] (top a b v))
/-- 选取 i 使 ![b, a, a] j = ![a, b, a + b] i。 -/ theorem valuationLeM_2 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (j : Fin 3) :
    ∃ i, ![b, a, a] j = ![a, b, a + b] i := by
  fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
/-- 求出 valIdL v (![a, b, a + b] (top a b v)) 的等价表达式。 -/ theorem valuationEqEq_34 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    valIdL v (![a, b, a + b] (top a b v)) = valIdL v (![b, a, a] (top a b v)) + intCoeff a b v := by
  obtain ⟨i, hi⟩ := valuationLeM_2 a b v (top a b v)
  have := coeffLeTop a b v i
  rw [← hi] at this
  unfold intCoeff
  omega
/-- 用理想定义 idealNeZero。 -/ def idealNeZero (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * (a + b)}) (by simpa using h)).toFinset
/-- 化简后得到和的等价条件。 -/ theorem asIdealIff (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ idealNeZero a b h ↔ a * b * (a + b) ∈ v.asIdeal := by
  simp [idealNeZero, Ideal.dvd_span_singleton]
/-- 给出 d * ((250000 * r + 1 + 4) * θ) 的上界。 -/
theorem addLeMatrixCond (r d ht θ logarithmicRadical logDiscr_2 MatrixCond_3 OfAssociativeAlgebraOfAssociativeTheory_2 SL valuationEq_254 logarithmicRadicalLogDiscr logarithmicRadicalLogDiscr_2 P : ℝ) (hr : 10 ≤ r) (hd : 0 < d) (hθ : θ ≤ 500 * ht)
    (hRkE : 40 * r ^ 2 ≤ ht) (hineq : logarithmicRadical + (1 + 2 / r) * logDiscr_2 ≤ (1 / 2 - 4 / r) * ht) (hSM : 0 ≤ MatrixCond_3) (hP : 0 ≤ P)
    (hL : r * SL ≤ r * logarithmicRadicalLogDiscr + (r + 2) * logarithmicRadicalLogDiscr_2 + MatrixCond_3) (hminAux : logarithmicRadicalLogDiscr ≤ d * logarithmicRadical) (hδ : logarithmicRadicalLogDiscr_2 ≤ d * logDiscr_2)
    (hX : d * (θ - ht - 4) ≤ OfAssociativeAlgebraOfAssociativeTheory_2) (hM : d * (3 * ht - 8) ≤ MatrixCond_3 + P) (hN : valuationEq_254 + P ≤ d * (3 * θ)) :
    d * ((250000 * r + 1 + 4) * θ) ≤ 100000 * r * MatrixCond_3 + (250000 * r - 1 / 2) * OfAssociativeAlgebraOfAssociativeTheory_2 - (100000 * r + 3) * SL -
      6 * valuationEq_254 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d := by
  have hr0 : 0 < r := by linarith
  have hHeightBound : r * logarithmicRadical + (r + 2) * logDiscr_2 ≤ (r / 2 - 4) * ht := by
    have := mul_le_mul_of_nonneg_left hineq hr0.le
    have e1 : r * (logarithmicRadical + (1 + 2 / r) * logDiscr_2) = r * logarithmicRadical + (r + 2) * logDiscr_2 := by field_simp; try ring
    have e2 : r * ((1 / 2 - 4 / r) * ht) = (r / 2 - 4) * ht := by field_simp; try ring
    linarith
  have hL2 : r * SL ≤ d * ((r / 2 - 4) * ht) + MatrixCond_3 := by
    have h1 : r * logarithmicRadicalLogDiscr ≤ r * (d * logarithmicRadical) := mul_le_mul_of_nonneg_left hminAux hr0.le
    have h2 : (r + 2) * logarithmicRadicalLogDiscr_2 ≤ (r + 2) * (d * logDiscr_2) := mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : d * (r * logarithmicRadical + (r + 2) * logDiscr_2) ≤ d * ((r / 2 - 4) * ht) := mul_le_mul_of_nonneg_left hHeightBound hd.le
    ring_nf at h1 h2 h3 hL ⊢
    linarith
  have hDivNonnegEq : 0 ≤ ht := by nlinarith [sq_nonneg r]
  suffices h : r * (d * ((250000 * r + 1 + 4) * θ)) ≤ r * (100000 * r * MatrixCond_3 + (250000 * r - 1 / 2) * OfAssociativeAlgebraOfAssociativeTheory_2 -
      (100000 * r + 3) * SL - 6 * valuationEq_254 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d) from
    le_of_mul_le_mul_left h hr0
  have c0 : 0 ≤ 100000 * r ^ 2 - 100003 * r := by nlinarith
  have k1A : (100000 * r ^ 2 - 100003 * r) * (d * (3 * ht - 8)) ≤ (100000 * r ^ 2 - 100003 * r) * (MatrixCond_3 + P) := mul_le_mul_of_nonneg_left hM c0
  have k2A : r * (250000 * r - 1 / 2) * (d * (θ - ht - 4)) ≤ r * (250000 * r - 1 / 2) * OfAssociativeAlgebraOfAssociativeTheory_2 :=
    mul_le_mul_of_nonneg_left hX (by nlinarith)
  have k3 : (100000 * r + 3) * (r * SL) ≤ (100000 * r + 3) * (d * ((r / 2 - 4) * ht) + MatrixCond_3) := mul_le_mul_of_nonneg_left hL2 (by linarith)
  have k4 : 6 * r * (valuationEq_254 + P) ≤ 6 * r * (d * (3 * θ)) := mul_le_mul_of_nonneg_left hN (by linarith)
  have k5 : 0 ≤ (3 * r - 3) * MatrixCond_3 := mul_nonneg (by linarith) hSM
  have k6 : 0 ≤ 6 * r * P := by positivity
  have frameA6 : d * ((47 / 2) * r * θ) ≤ d * ((47 / 2) * r * (500 * ht)) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have frame7 : d * (88240 * r * (40 * r ^ 2)) ≤ d * (88240 * r * ht) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have frameAux_21 : d * (1800020 * r ^ 2) ≤ d * (2929600 * r ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have frameAux_36 : 0 ≤ d * (800026 * r + 12 * ht) := by positivity
  ring_nf at k1A k2A k3 k4 k5 k6 frameA6 frame7 frameAux_21 frameAux_36 ⊢
  linarith
end FactorialOrderCond
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M50792
open scoped BigOperators
namespace Arithmetic.Flat.SlopeTwoReduction.FactorialOrderCond
/-- 以 (numberFieldAbcStatement r : ℝ) ^ 3 为上界。 -/
theorem powBoundAux_643 (r : ℕ) (hr : 1 ≤ r) : 100 * ((exSubalgAlgIndep r : ℝ) * (r ^ 2 + 2)) ≤ (numberFieldAbcStatement r : ℝ) ^ 3 := by
  have h₁ : 100 * (exSubalgAlgIndep r * (r ^ 2 + 2)) ≤ 50 * exSubalgAlgIndep r * symbolAux r := by
    rw [show 100 * (exSubalgAlgIndep r * (r ^ 2 + 2)) = 50 * exSubalgAlgIndep r * (2 * (r ^ 2 + 2)) by ring]
    refine Nat.mul_le_mul_left _ ?_
    unfold symbolAux
    nlinarith [Nat.zero_le r, Nat.zero_le (r ^ 2), Nat.zero_le (r ^ 3)]
  exact_mod_cast (h₁.trans (expIff r hr)).trans (Nat.le_self_pow three_ne_zero _)
/-- 以 d * (K * θ) 为上界。 -/ theorem massLeMul {α β : Type} [Fintype β] (S : Finset α) {up N δ mass : α → ℝ} {mult V o : β → ℝ} {T r d θ R K : ℝ}
    (hENNRealGt : ∀ v, 0 ≤ mass v) (hmult : ∀ v, 0 ≤ mult v) (ho : ∀ v, 0 ≤ o v)
    (hupAux : ∀ v ∈ S, up v ≤ 16 * T * (r ^ 2 + 2) * (N v + δ v)) (hV : ∀ v, |V v| ≤ (8 * T + 3) * o v + (46 * T + 20) * r)
    (hm : ∑ v, mult v = d) (hN : ∑ v ∈ S, N v * mass v + ∑ v, mult v * o v ≤ d * (3 * θ))
    (hδ : ∑ v ∈ S, δ v * mass v ≤ d * R) (hR : R ≤ θ) (hθ : 4 * r ≤ θ) (hT : 1 ≤ T) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hK : 100 * (T * (r ^ 2 + 2)) ≤ K) : ∑ v ∈ S, up v * mass v + ∑ v, mult v * |V v| ≤ d * (K * θ) := by
  have hc : T ≤ T * (r ^ 2 + 2) := le_mul_of_one_le_right (by linarith) (by nlinarith)
  rw [mul_assoc 16 T] at hupAux
  generalize T * (r ^ 2 + 2) = c at *
  have h₁ : ∑ v ∈ S, up v * mass v ≤ 16 * c * (∑ v ∈ S, N v * mass v + ∑ v ∈ S, δ v * mass v) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v hvAux => by nlinarith [mul_le_mul_of_nonneg_right (hupAux v hvAux) (hENNRealGt v)]
  have h₂ : ∑ v, mult v * |V v| ≤ 16 * c * ∑ v, mult v * o v + 17 * c * θ * d := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have : |V v| ≤ 16 * c * o v + 17 * c * θ := by
      nlinarith [hV v, mul_le_mul_of_nonneg_right (show 8 * T + 3 ≤ 16 * c by linarith) (ho v),
        mul_le_mul_of_nonneg_right (show 46 * T + 20 ≤ 68 * c by linarith) hr, mul_le_mul_of_nonneg_left hθ (show 0 ≤ c by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left this (hmult v)]
  have h₃ : 0 ≤ d * θ := mul_nonneg hd (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hN (show 0 ≤ c by linarith),
    mul_le_mul_of_nonneg_left (hδ.trans (mul_le_mul_of_nonneg_left hR hd)) (show 0 ≤ c by linarith),
    mul_le_mul_of_nonneg_right hK h₃, mul_nonneg (show 0 ≤ c by linarith) h₃]
end Arithmetic.Flat.SlopeTwoReduction.FactorialOrderCond
end

section -- P.M33494
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open APF.ResGeo (PFC)
namespace SlopeTwoCriterion
/-- 由和类型与积类型的基数公式比较局部模型数和辅助变量数。 -/ theorem cardBound_289 (r : ℕ) : Fintype.card (FrameTopSideSideData r) ≤ Fintype.card (IhCases r) := by
  simp only [IhCases, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega
/-- 用 r≥1 给出单个坐标的指数范围下界 8(r+1)³。 -/ theorem coeffLeCard (r : ℕ) (hr : 1 ≤ r) : 8 * (r + 1) ^ 3 ≤ exSubalgAlgIndep r * symbolAux r + 1 := by
  simp only [exSubalgAlgIndep, symbolAux]
  have h : 1 ≤ 10 ^ 5 * r := by omega
  calc 8 * (r + 1) ^ 3 = 1 * (8 * (r + 1) ^ 3) := by ring
    _ ≤ 10 ^ 5 * r * (8 * (r + 1) ^ 3) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_succ _
/-- 辅助变量数由上述下界的平方控制，因而不超过统一规模的六次幂表达式。 -/ theorem cardBound_215 (r : ℕ) (hr : 1 ≤ r) : Fintype.card (IhCases r) ≤ numberFieldAbcStatement r := by
  have hq := coeffLeCard r hr
  have h6Aux : (exSubalgAlgIndep r * symbolAux r + 1) ^ 2 ≤ numberFieldAbcStatement r := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (8 * (r + 1) ^ 3) ^ 2 ≤ (exSubalgAlgIndep r * symbolAux r + 1) ^ 2 := Nat.pow_le_pow_left hq 2
  have hc : Fintype.card (IhCases r) ≤ (8 * (r + 1) ^ 3) ^ 2 := by
    simp only [IhCases, FrameTopSideSideData, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring_nf
    nlinarith [Nat.zero_le (r ^ 6), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 3), Nat.zero_le r]
  omega
/-- 由单个坐标的指数范围下界得到总规模至少为三。 -/ theorem powLePowRightOneLePowLe (r : ℕ) (hr : 1 ≤ r) : 3 ≤ numberFieldAbcStatement r := by
  have hq := coeffLeCard r hr
  have h1 : (exSubalgAlgIndep r * symbolAux r + 1) ^ 1 ≤ numberFieldAbcStatement r := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at h1
  omega
/-- 将乘积 ab(a+b) 的对数范数拆成三个因子的贡献，每项均不超过 θ。 -/ theorem normFinrankLeMul {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : ElimInrH x θ a b) :
    logNorm (a * b * (a + b)) ≤ 3 * θ := by
  have h1 := (FpDual.arithmeticAllDegreesForm_7 F (a * b * (a + b)) 1).2
  have h2 := (FpDual.arithmeticAllDegreesForm_7 F (a * b) (a + b)).1
  have h3 := (FpDual.arithmeticAllDegreesForm_7 F a b).1
  obtain ⟨ha, hb', hab, -⟩ := hb.le
  linarith
/-- 由 a 的局部高度非负得到 θ 非负。 -/ theorem valueNonneg_50 {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : ElimInrH x θ a b) :
    0 ≤ θ := le_trans (Real.log_nonneg (le_max_left _ _)) hb.le.1
/-- 把自然数尺度 r 转为实数表达式 30(t+1)。 -/ theorem cellEqAdd (t : ℕ) : ((cellA t : ℕ) : ℝ) = 30 * ((t : ℝ) + 1) := by
  simp [cellA]
/-- 记 s=1/(t+1)，于是 2/r=s/15。若斜率为 2+s 的界失效，就同时满足局部覆盖的高度下限、根基判别式界和全局消失阈值。 -/
theorem powBoundAux_1004 (t : ℕ) (h N L l X c : ℝ) (hN : 0 ≤ N) (hL : 0 ≤ L) (hl : 1 ≤ l) (hX : l ^ 2 ≤ X) (hc : 0 ≤ c)
    (hlt : (2 + 1 / ((t : ℝ) + 1)) * N + (2 + 1 / ((t : ℝ) + 1)) * L + (c + 40 * ((cellA t : ℕ) : ℝ) ^ 2) * X < h) :
    h + 320 * (l ^ 2 + L) ≤ 500 * h ∧ 40 * ((cellA t : ℕ) : ℝ) ^ 2 ≤ h ∧
    N + (1 + 2 / ((cellA t : ℕ) : ℝ)) * L ≤ (1 / 2 - 4 / ((cellA t : ℕ) : ℝ)) * h ∧ c * X ≤ h := by
  rw [cellEqAdd] at hlt ⊢
  set s : ℝ := 1 / ((t : ℝ) + 1) with hs
  have ht1Aux : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact ht1Aux
  have e2 : 2 / (30 * ((t : ℝ) + 1)) = s / 15 := by rw [hs]; field_simp; ring
  have e4 : 4 / (30 * ((t : ℝ) + 1)) = 2 * s / 15 := by rw [hs]; field_simp; ring
  rw [e2, e4]
  have hm : (36000 : ℝ) ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 := by nlinarith
  have hl2Aux : (1 : ℝ) ≤ l ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ X := le_trans hl2Aux hX
  have hcXImpl : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have realAux_58 : 36000 * l ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hm1 : 40 * (30 * ((t : ℝ) + 1)) ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hNsImpl : 0 ≤ (2 + s) * N := mul_nonneg (by linarith) hN
  have hBaseChangeEq_2 : 0 ≤ (2 + s) * L := mul_nonneg (by linarith) hL
  have hsum : (c + 40 * (30 * ((t : ℝ) + 1)) ^ 2) * X = c * X + 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by ring
  rw [hsum] at hlt
  refine ⟨by nlinarith, by linarith, ?_, by linarith⟩
  have hH : 0 ≤ h - (2 + s) * N - (2 + s) * L := by linarith
  have ha : 0 ≤ 1 / 2 - 2 * s / 15 := by linarith
  have k1A := mul_nonneg ha hH
  have k2A := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 7 - 4 * s)) hN
  have k3 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 5 - 4 * s)) hL
  nlinarith
/-- 分别取三元组中的三个位置，写出对应的维特坐标多项式。 -/ theorem symbolEq_5 (p : ℕ) [Fact p.Prime] {r : ℕ} (f : FrameTopSideSideData r) :
    symbol p 2 f.computableGt = ![symbol p 2 (X (.inl 0) : MvPolynomial (IhCases r) ℤ), symbol p 2 (X (.inl 1)),
      symbol p 2 (X (.inl 0) : MvPolynomial (IhCases r) ℤ) + symbol p 2 (X (.inl 1))] f.fldE ∧
    symbol p 2 f.snd = ![symbol p 2 (X (.inl 1) : MvPolynomial (IhCases r) ℤ), symbol p 2 (X (.inl 0)), symbol p 2 (X (.inl 0))] f.fldE := by
  simp only [FrameTopSideSideData.computableGt, FrameTopSideSideData.snd]
  generalize f.fldE = j
  fin_cases j <;> simp [symbol]
/-- 在深度二的前两个维特分量上，逐项验证多项式代入与坐标求值相容。 -/ theorem subfieldEq_43 (hEq34 : PrimeMvPolyCond_9) {p : ℕ} [Fact p.Prime] {ι : Type} (B A : MvPolynomial (Fin 2) (PFC p))
    (z : ι → WittVectorSubfieldCarrier p) (i j : ι) :
    ev (PFC p) (fun _ : ι => 2) z (natDegreeLtDerivative B A (symbol p 2 (X i : MvPolynomial ι ℤ)) (symbol p 2 (X j))) =
      natDegreeLtDerivative B A (z i) (z j) := by
  have hvAux := (hEq34 p 2 0 ι Empty (fun e => e.elim) z (by norm_num)).2.1
  have c0 : ∀ l, ev (PFC p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0) = (z l).coeff 0 :=
    fun l => by simpa using hvAux (X l) 0 (by norm_num)
  have c1 : ∀ l, ev (PFC p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1) = (z l).coeff 1 :=
    fun l => by simpa using hvAux (X l) 1 (by norm_num)
  have hae : ∀ (Q : MvPolynomial (Fin 2) (PFC p)) (x y : ExpSr p 2 ι), ev (PFC p) (fun _ : ι => 2) z (aeval ![x, y] Q) =
        aeval ![ev (PFC p) (fun _ : ι => 2) z x, ev (PFC p) (fun _ : ι => 2) z y] Q := by
    intro Q x y
    have hf : (fun k => ev (PFC p) (fun _ : ι => 2) z (![x, y] k)) = ![ev (PFC p) (fun _ : ι => 2) z x, ev (PFC p) (fun _ : ι => 2) z y] := by
      funext k
      fin_cases k <;> rfl
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
  simp only [natDegreeLtDerivative, addZeroUnfold, map_add, map_mul, map_sub, map_pow, hae, c0, c1]
end SlopeTwoCriterion
open SlopeTwoCriterion in
/-- 反设斜率二的界失效。选取使 ab(a+b) 可逆且合格多项式同时消失的剩余点。在此点，非消失引理给出的多项式的正次幂也必须为零，矛盾。 -/ theorem hbaseHcert : SlopeTwoCriterion := by
  intro hEq34 hbase hcov hcert E C hE hC t F _ _ x hx0 hx1
  -- 假设相反的条件 hlt，以下推出矛盾。
  by_contra hlt
  push_neg at hlt
  have hr : 10 ≤ cellA t := by simp only [cellA]; omega
  have subgroupAux_124 : 3 ≤ numberFieldAbcStatement (cellA t) := powLePowRightOneLePowLe _ (by omega)
  obtain ⟨a, b, hb⟩ := hbase F x hx0 hx1
  have hN := abcStatementNonneg x
  have hL := valueNonneg_11 F
  have hd : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (1 + Real.log (finrank ℚ F)) ^ E := pow_le_pow_right₀ hd hE
  have hcast : ((cellAux_3 C t : ℕ) : ℝ) = (C (numberFieldAbcStatement (cellA t)) (numberFieldAbcStatement (cellA t)) : ℝ) + 40 * ((cellA t : ℕ) : ℝ) ^ 2 := by
    simp [cellAux_3]
  rw [hcast] at hlt
  obtain ⟨h1, h2, h3, h4⟩ := powBoundAux_1004 t (AbcStatement.ht x) (AbcStatement.logarithmicRadical x) (logRootDiscr F) _ _ _ hN hL hd hX
    (Nat.cast_nonneg _) hlt
  have hflatA : logFinrank_4 2 F = 320 * ((1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F) := by
    simp only [logFinrank_4]; norm_num
  have hflat0 : 0 ≤ logFinrank_4 2 F := by rw [hflatA]; positivity
  obtain ⟨c, continuousAux_100, hcz, hadm⟩ := hcov F x _ a b (cellA t) hr hb (by rw [hflatA]; linarith) h2 h3
  have hValuePos_26 := valueNonneg_50 hb
  obtain ⟨p, hp, σ, u, hu, hCardEq_15, hKpAux, htRank⟩ := hC _ subgroupAux_124 F (IhCases (cellA t)) (FrameTopSideSideData (cellA t)) (FrameTopSideSideData (cellA t))
    (Fin 6 → Fin (exSubalgAlgIndep (cellA t) * symbolAux (cellA t) + 1)) _ c (a * b * (a + b))
    (cardBound_215 _ (by omega)) (le_trans (cardBound_289 _) (cardBound_215 _ (by omega)))
    (le_trans (cardBound_289 _) (cardBound_215 _ (by omega)))
    (by simp [Fintype.card_fun, numberFieldAbcStatement]) le_rfl hb.eq.2
    (by
      rw [continuousAux_100]
      have hK : (3 : ℝ) ≤ numberFieldAbcStatement (cellA t) := by exact_mod_cast subgroupAux_124
      nlinarith [normFinrankLeMul hb])
    (by rw [continuousAux_100]; linarith)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨B, A, hExpBd9, hframe, hnz⟩ := hcert p hp2
  have hz : ∀ i : Fin 2, u ^ c.w (.inl i) * σ (c.z (.inl i)) = u * σ (![a, b] i) := fun i => by
    rw [(hcz i).1, (hcz i).2, pow_one]
  have hunit : IsUnit (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) * (u ^ c.w (.inl 1) * σ (c.z (.inl 1))) *
      (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) + u ^ c.w (.inl 1) * σ (c.z (.inl 1)))) := by
    rw [hz 0, hz 1]
    have e : u * σ (![a, b] 0) * (u * σ (![a, b] 1)) * (u * σ (![a, b] 0) + u * σ (![a, b] 1)) = u ^ 3 * σ (a * b * (a + b)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_add]; ring
    rw [e]
    exact (hu.pow 3).mul hCardEq_15
  obtain ⟨i, hi⟩ := hnz _ _ hunit
  have hP : ∀ f : FrameTopSideSideData (cellA t), natDegreeLtDerivative (B i f.fldE) (A i f.fldE) (symbol p 2 f.computableGt) (symbol p 2 f.snd) =
      natDegreeLtDerivative (B i 0) (A i 0) (symbol p 2 (X (.inl 0) : MvPolynomial (IhCases (cellA t)) ℤ))
        (symbol p 2 (X (.inl 1))) := fun f => by
    obtain ⟨e1, e2⟩ := symbolEq_5 p f
    rw [e1, e2]
    exact hframe _ _ _ i f.fldE
  have hzeroA := htRank _ (hadm p hKpAux (B i) (A i) _ (fun v => hExpBd9 i v) hP)
  rw [map_pow, subfieldEq_43 hEq34] at hzeroA
  exact hi (pow_eq_zero_iff (by simp [exSubalgAlgIndep]; omega) |>.mp hzeroA)
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M75159
namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm
/-- 记录整环、局部大小、同余和维特求值各步所需的引理。 -/ structure ConductorElementArchElementData : Prop where
  ring : ArithAllDegreesFormCond_7
  hValueEqZero_4 : NumFieldDifferentIdealCond_3
  conductor : NumFieldSurjectiveCond
  mvPolyNorm : ArithAllDegreesFormCond_83
  element : ArithFlatCond_8
  arch : ArithFlatCond_4
  place : ArithFlatCond_5
  inlDerivative : ArithFlatCond_10
  elementAux : ArithFlatCond_7
  values : ArithFlatCond_3
  identity : PrimeMvPolyCond_35
  grpOver : PrimeMvPolyCond_9
  formula : ArithFlatCond
/-- 合并有限位整除和无穷位估计，借助多项式取值与维特坐标的相容性导出加权消失条件。 -/
theorem formulaElement (h : ConductorElementArchElementData) (hc : NumFieldFractionalIdealCond_2) (hb : NumFieldFractionalIdealCond) (hr : NumFieldInfinitePlaceCond) :
    IdealMvPolyCond_21 := h.formula (h.elementAux (h.element (h.mvPolyNorm h.hValueEqZero_4 h.conductor) hb) (h.arch hc) (h.place hb hr))
    (h.values h.ring (h.inlDerivative hc)) h.identity h.grpOver
namespace SlopeTwoReduction
/-- 汇集局部选择、辅助整数、全局求和、覆盖以及非消失引理。 -/ structure BirationalData : Prop where
  two : KaehlerDifferentialCond
  loc : ArithAllDegreesFormCond_79
  second : PrimeDepCond_10
  mulReal : SymbolCond
  classesTable : CardH
  mono : PrimeMvPolyCond_32
  step : ArithFixedDegreeCond_4
  fmA : ModelAlgIccCond
  base : ArithCond_30
  choice : ModelNumFieldCond
  finrankCastPos : SubmonoidCondCond_2
  finite : FactorialOrderCond_2
  infinite : FactorialOrderCond_3
  sumsA : NumFieldHeightOneSpectrum_6
  cover : FactorialOrderCond
  slope : SlopeTwoCriterion
/-- 在消失估计中取深度二，将规模 a 放大到 5a²。借助局部覆盖和非消失引理得到斜率二的界。 -/
theorem slopeTwoFromLocalBounds (h : ConductorElementArchElementData) (s : BirationalData) (hc : NumFieldFractionalIdealCond_2) (hb : NumFieldFractionalIdealCond) (hr : NumFieldInfinitePlaceCond)
    {E : ℕ} {B : ℕ → ℕ → ℕ} (hE : 2 ≤ E) (hB : ∀ a, 2 ≤ a → NumFieldCardCond_8 E 2 a (B a)) :
    SlopeTwoWith (cellAux_3 fun a => arithmeticFlat (B (5 * a ^ 2))) E := have loc := s.loc h.hValueEqZero_4
  s.slope h.grpOver (s.base hb)
    (s.cover s.two loc s.choice (s.finite h.ring s.two loc (s.finrankCastPos hc)) (s.infinite h.ring s.two loc hb) s.sumsA
      s.fmA (s.step s.second) s.mono)
    (s.classesTable s.second (s.mulReal s.second)) E _ hE fun a ha =>
      formulaElement h hc hb hr E 2 a _ two_pos ha (hB _ (by nlinarith))
end SlopeTwoReduction
end Arithmetic.Flat
end
