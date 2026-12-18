import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.DerivativeElimination
import Conjectures.Goldbach.AlreadRidoutPlaces.RidoutParameters

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 将整数 Witt 多项式的齐次性和系数估计用于定量逼近。 -/

/- P.M17470 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.WittStructureIntIsWeightedHomogeneous
   直接导入 P.M20967。-/
section
noncomputable section
namespace Arithmetic.Roth.StructureWittPolynomialEqSumCMulTheory
open APF APF.PPM.WCP MvPolynomial
/-- 给变量代入指定权次的齐次式后，总权次符合复合规则。 原名 w439130.v447140.w380431.w704981。-/
theorem homogeneousSubstitution {σ τ R : Type*} [CommRing R] {w : σ → ℕ} {w' : τ → ℕ}
    {φ : MvPolynomial τ ℤ} {D : ℕ} (hφ : IsWeightedHomogeneous w' φ D) {g : τ → MvPolynomial σ R}
    (hg : ∀ t, IsWeightedHomogeneous w (g t) (w' t)) : IsWeightedHomogeneous w (aeval g φ) D := by
  rw [φ.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R),
    ← hφ (mem_support_iff.mp ha)]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  exact IsWeightedHomogeneous.prod _ _ _ fun t _ => (hg t).pow (a t)
section Structure
variable (p : ℕ) [Fact p.Prime]
/-- 对每个幽灵分量求和项计算素数幂放大的权次。 原名 w439130.v447140.w380431.w463479。-/
theorem homogeneousGhostTerm {σ : Type*} (W : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ) (hi : i ≤ m)
    (hf : IsWeightedHomogeneous W f (e * p ^ i)) :
    IsWeightedHomogeneous W (C (p : ℤ) ^ i * f ^ p ^ (m - i)) (e * p ^ m) := by
  rw [← C_pow]
  have h := (hf.pow (p ^ (m - i))).C_mul ((p : ℤ) ^ i)
  convert h using 1
  rw [smul_eq_mul, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
/-- 由逐层递推得到 Witt 结构多项式的加权齐次性。 原名 w439130.v447140.w380431.w845917。-/
theorem homogeneousWittStructure {idx : Type} (w : idx → ℕ) {Φ : MvPolynomial idx ℤ} {D : ℕ}
    (hΦ : IsWeightedHomogeneous w Φ D) (m : ℕ) :
    IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2) (wittStructureInt p Φ m) (D * p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hprop := wittStructureInt_prop p Φ m
  conv at hprop => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one] at hprop
  have hR : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ) (D * p ^ m) := by
    refine homogeneousSubstitution (w' := fun b => w b * p ^ m) ?_ fun b => ?_
    · intro a ha
      have h := hΦ ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] at h ⊢
      rw [← h, Finset.sum_mul]
      simp only [mul_assoc]
    · rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      simp only [map_mul, map_pow, rename_C, rename_X]
      exact homogeneousGhostTerm p _ _ (w b) i m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (isWeightedHomogeneous_X ℤ (fun x : idx × ℕ => w x.1 * p ^ x.2) (b, i))
  have hS : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i)) (D * p ^ m) :=
    IsWeightedHomogeneous.sum _ _ _ fun i hi =>
      homogeneousGhostTerm p _ _ D i m (Finset.mem_range.mp hi).le (ih i (Finset.mem_range.mp hi))
  have hT : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (C (p : ℤ) ^ m * wittStructureInt p Φ m) (D * p ^ m) := by
    have heq : C (p : ℤ) ^ m * wittStructureInt p Φ m =
        bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ -
          ∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i) := by
      rw [← hprop]; ring
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hR hS
  intro a ha
  apply hT
  rw [← C_pow, coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha
end Structure
section erwInProof
variable {p : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R] (W : σ → ℕ)
/-- 要求第 j 层的齐次次数等于基本权次乘 p 的 j 次幂。 原名 w439130.v447140.w380431.w051274。-/
def HomogeneousWitt (e : ℕ) (x : WittVector p (MvPolynomial σ R)) : Prop :=
  ∀ j, IsWeightedHomogeneous W (x.coeff j) (e * p ^ j)
variable {W}
/-- 以相等的基本权次改写分量条件。 原名 w439130.v447140.w380431.w051274.v712382。-/
theorem HomogeneousWitt.changeWittWeight {e f : ℕ} {x : WittVector p (MvPolynomial σ R)} (hx : HomogeneousWitt W e x) (h : e = f) :
    HomogeneousWitt W f x := h ▸ hx
/-- 零向量的各个分量满足任意权次要求。 原名 w439130.v447140.w380431.w848830。-/
theorem homogeneousWittZero (e : ℕ) : HomogeneousWitt W e (0 : WittVector p (MvPolynomial σ R)) := fun j => by
  rw [WittVector.zero_coeff]; exact isWeightedHomogeneous_zero R W _
/-- 用 Witt 加法多项式保持同权次条件。 原名 w439130.v447140.w380431.w051274.add。-/
theorem HomogeneousWitt.add {e : ℕ} {x y : WittVector p (MvPolynomial σ R)} (hx : HomogeneousWitt W e x)
    (hy : HomogeneousWitt W e y) : HomogeneousWitt W e (x + y) := fun j => by
  rw [WittVector.add_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous (fun _ : Fin 2 => e) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) e :=
    (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
  refine homogeneousSubstitution (homogeneousWittStructure p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i
/-- Witt 相乘时两个基本权次相加。 原名 w439130.v447140.w380431.w051274.mul。-/
theorem HomogeneousWitt.mul {e f : ℕ} {x y : WittVector p (MvPolynomial σ R)} (hx : HomogeneousWitt W e x)
    (hy : HomogeneousWitt W f y) : HomogeneousWitt W (e + f) (x * y) := fun j => by
  rw [WittVector.mul_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous ![e, f] (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (e + f) := by
    simpa using (isWeightedHomogeneous_X ℤ ![e, f] 0).mul (isWeightedHomogeneous_X ℤ ![e, f] 1)
  refine homogeneousSubstitution (homogeneousWittStructure p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i
/-- 整数常值向量在每个分量上都具有零次权重。 原名 w439130.v447140.w380431.w507776。-/
theorem homogeneousWittInt (c : ℤ) : HomogeneousWitt W 0 (c : WittVector p (MvPolynomial σ R)) := fun j => by
  rw [← map_intCast (WittVector.map (Int.castRingHom (MvPolynomial σ R)) :
      WittVector p ℤ →+* WittVector p (MvPolynomial σ R)) c, WittVector.map_coeff, eq_intCast,
    ← map_intCast (C : R →+* MvPolynomial σ R), zero_mul]
  exact isWeightedHomogeneous_C W _
/-- 对幂次归纳，将基本权次乘以指数。 原名 w439130.v447140.w380431.w051274.pow。-/
theorem HomogeneousWitt.pow {e : ℕ} {x : WittVector p (MvPolynomial σ R)} (hx : HomogeneousWitt W e x) (k : ℕ) :
    HomogeneousWitt W (k * e) (x ^ k) := by
  induction k with
  | zero => simpa using homogeneousWittInt (p := p) (W := W) 1
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hx
/-- 将乘法权次公式推广到有限积。 原名 w439130.v447140.w380431.w980453。-/
theorem homogeneousWittProduct {ι : Type*} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ R)) (e : ι → ℕ)
    (hx : ∀ i ∈ s, HomogeneousWitt W (e i) (x i)) : HomogeneousWitt W (∑ i ∈ s, e i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using homogeneousWittInt (p := p) (W := W) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).mul (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))
/-- 将加法闭合性推广到有限和。 原名 w439130.v447140.w380431.w932273。-/
theorem homogeneousWittSum {ι : Type*} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ R)) (e : ℕ)
    (hx : ∀ i ∈ s, HomogeneousWitt W e (x i)) : HomogeneousWitt W e (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using homogeneousWittZero (p := p) (R := R) (W := W) e
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).add (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))
end erwInProof
section Universal
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [CommRing K] (w : ι → ℕ)
/-- 计算指定变量在 Witt 坐标代换下各层的权次。 原名 w439130.v447140.w380431.w382814。-/
theorem homogeneousCoordinate (l : ι) :
    HomogeneousWitt (fun v : inrE dep => w v.1.1 * p ^ v.1.2) (w l) (aevalId p dep K l) := fun j => by
  rw [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · exact isWeightedHomogeneous_X K (fun v : inrE dep => w v.1.1 * p ^ v.1.2) (⟨(l, j), h⟩ : inrE dep)
  · exact isWeightedHomogeneous_zero K _ _
/-- 从坐标条件推出多项式在 Witt 向量上取值的齐次性。 原名 w439130.v447140.w380431.w813962。-/
theorem homogeneousEvaluation {d : ℕ} (G : MvPolynomial ι ℤ) (hG : G.IsWeightedHomogeneous w d) :
    HomogeneousWitt (fun v : inrE dep => w v.1.1 * p ^ v.1.2) d (aeval (aevalId p dep K) G) := by
  rw [G.as_sum, map_sum]
  refine homogeneousWittSum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, Finsupp.prod]
  refine ((homogeneousWittInt _).mul (homogeneousWittProduct a.support _ (fun l => a l * w l)
    fun l _ => (homogeneousCoordinate K w l).pow (a l))).changeWittWeight ?_
  rw [zero_add, ← hG (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum]
  rfl
/-- 把有限支集上的权写成坐标权的加权和。 原名 w439130.v447140.w380431.w862867。-/
theorem weightOfFinsupp (n : ℕ) (a : ProjH (fun _ : ι => n)) :
    idlEqP p (fun l => (w l : ℝ)) a =
      (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (fun v : inrE (fun _ : ι => n) => w v.1.1 * p ^ v.1.2) a : ℝ) := by
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ]
  ring
end Universal
end Arithmetic.Roth.StructureWittPolynomialEqSumCMulTheory
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial StructureWittPolynomialEqSumCMulTheory
/-- 将齐次次数条件转换成所需的子模支集限制。 原名 w439130.v447140.w949844。-/
theorem weightedSupportCriterion : LiftCoordinateWeight := by
  intro p _ ι _ _ w n d j G hG _
  rw [smDep2, mem_restrictSupport_iff]
  intro a ha
  have h := homogeneousEvaluation (p := p) (dep := fun _ : ι => n) (ResGeo.PFC p) w G hG j
    (mem_support_iff.mp (Finset.mem_coe.mp ha))
  show idlEqP p (fun l => (w l : ℝ)) a = _
  rw [weightOfFinsupp, h]
  push_cast
  ring
end Arithmetic.Roth
end
end

/- P.M21151 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.KeyUnfold
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
open MvPolynomial
/-- 利用互素性从二元齐次式取值处的整除关系推出横轴系数的整除。 原名 w439130.v447140.w659449。-/
theorem proveAxisDivisibility : axisDivisibility := by
  intro d F x y l k hF hxy _hl hy hMvPolynomialEqMapMul
  have key : y ∣ evalPair F x y - x ^ d * evalPair F 1 0 := by
    unfold evalPair
    rw [eval_eq', eval_eq', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun s hs => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hd : s 0 + s 1 = d := by
      have h := hF (mem_support_iff.mp hs)
      rw [Finsupp.weight_eq_sum, Fin.sum_univ_two] at h
      simpa using h
    rcases Nat.eq_zero_or_pos (s 1) with h1 | h1
    · have h0 : d = s 0 := by omega
      rw [h1, h0]
      simp only [pow_zero]
      exact ⟨0, by ring⟩
    · obtain ⟨j, hj⟩ : ∃ j, s 1 = j + 1 := ⟨s 1 - 1, by omega⟩
      rw [hj]
      exact ⟨F.coeff s * x ^ s 0 * y ^ j, by ring⟩
  have hc : IsCoprime ((l : ℤ) ^ k) (x ^ d) := (hxy.of_isCoprime_of_dvd_right hy).symm.pow_right
  have h3 := dvd_sub hMvPolynomialEqMapMul (hy.trans key)
  rw [sub_sub_cancel] at h3
  exact hc.dvd_of_dvd_mul_left h3
end Arithmetic.Roth
end

/- P.M22917 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.NatAbsNatAbsNeZero
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
/-- 计算选择部分素因子后所得乘积的素因子重数。 原名 w439130.v447140.w261750。-/
theorem filteredFactorization (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (q : ℕ) :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l).factorization q =
      if P q then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun l hl =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne_zero),
    Finsupp.finsetSum_apply]
  have h : ∀ l ∈ n.primeFactors.filter P,
      (l ^ n.factorization l).factorization q = if l = q then n.factorization l else 0 := by
    intro l hl
    rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).factorization_pow,
      Finsupp.single_apply]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  by_cases hq : q ∈ n.primeFactors
  · simp [Finset.mem_filter, hq]
  · have h0 : n.factorization q = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
    simp [Finset.mem_filter, hq, h0]
/-- 素数的自然数次幂非零，有限乘积仍非零。 原名 w439130.v447140.w143810。-/
theorem filteredProductNonzero (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l hl =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne_zero
/-- 从全分解中抽取一部分素数幂，其乘积整除原数。 原名 w439130.v447140.w318550。-/
theorem filteredProductDivides (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ l ∈ n.primeFactors.filter P, l ^ n.factorization l) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  refine (Nat.factorization_le_iff_dvd (filteredProductNonzero n P) hn).1
    (Finsupp.le_def.2 fun q => ?_)
  rw [filteredFactorization]
  split_ifs <;> simp
/-- 分离指定素因子并验证剩余因子互素。 原名 w439130.v447140.w052278。-/
theorem exceptionalCoprime : exceptionalDivisor := by
  intro a₀ y m ha hy hm hk
  have hA : a₀.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hy
  have hM : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hk' : ∀ l k : ℕ, l.Prime → l ^ k ∣ y.natAbs → l ^ k ∣ m.natAbs → l ^ k ∣ a₀.natAbs := by
    intro l k hl h1 h2
    have h := hk l k hl (by exact_mod_cast Int.ofNat_dvd_left.2 h1)
      (by exact_mod_cast Int.ofNat_dvd_left.2 h2)
    exact Int.ofNat_dvd_left.1 (by exact_mod_cast h)
  have carrierInProof_16 : commonValuationPart a₀ y m ∣ y.natAbs := filteredProductDivides _ _
  have hC0Impl : commonValuationPart a₀ y m ≠ 0 := filteredProductNonzero _ _
  have hcoverAdm : ∀ q, (commonValuationPart a₀ y m).factorization q =
      if q ∣ m.natAbs ∧ y.natAbs.factorization q ≤ a₀.natAbs.factorization q
      then y.natAbs.factorization q else 0 := fun q => filteredFactorization _ _ q
  have h1 : residualCoordinate a₀ y m * commonValuationPart a₀ y m = y.natAbs := Nat.div_mul_cancel carrierInProof_16
  have hU0Impl : residualCoordinate a₀ y m ≠ 0 := fun h => hY (by rw [← h1, h, zero_mul])
  have hSizeNonneg : ∀ q, (residualCoordinate a₀ y m).factorization q =
      if q ∣ m.natAbs ∧ y.natAbs.factorization q ≤ a₀.natAbs.factorization q
      then 0 else y.natAbs.factorization q := by
    intro q
    show (y.natAbs / commonValuationPart a₀ y m).factorization q = _
    rw [Nat.factorization_div carrierInProof_16, Finsupp.tsub_apply, hcoverAdm]
    split_ifs <;> simp
  have h2 : commonValuationPart a₀ y m ∣ a₀.natAbs := by
    refine (Nat.factorization_le_iff_dvd hC0Impl hA).1 (Finsupp.le_def.2 fun q => ?_)
    rw [hcoverAdm]
    split_ifs with h
    · exact h.2
    · exact Nat.zero_le _
  have h3 : separatedValuePart a₀ y m ∣ m.natAbs := filteredProductDivides _ _
  have hS0 : separatedValuePart a₀ y m ≠ 0 := filteredProductNonzero _ _
  have hCNeAdd : ∀ q, (separatedValuePart a₀ y m).factorization q =
      if ¬ q ∣ residualCoordinate a₀ y m then m.natAbs.factorization q else 0 :=
    fun q => filteredFactorization _ _ q
  have h4 : m.natAbs / separatedValuePart a₀ y m ∣ a₀.natAbs := by
    have hD0 : m.natAbs / separatedValuePart a₀ y m ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h3) (Nat.pos_of_ne_zero hS0)).ne'
    refine (Nat.factorization_le_iff_dvd hD0 hA).1 (Finsupp.le_def.2 fun q => ?_)
    rw [Nat.factorization_div h3, Finsupp.tsub_apply, hCNeAdd]
    by_cases hq : q ∣ residualCoordinate a₀ y m
    · rw [if_neg (not_not.2 hq), Nat.sub_zero]
      by_cases hp : q.Prime
      · have hLogLeU := (hp.dvd_iff_one_le_factorization hU0Impl).1 hq
        rw [hSizeNonneg] at hLogLeU
        split_ifs at hLogLeU with hP
        · omega
        · by_cases hMStrictBound : q ∣ m.natAbs
          · have hlt : ¬ y.natAbs.factorization q ≤ a₀.natAbs.factorization q :=
              fun h => hP ⟨hMStrictBound, h⟩
            have hd := hk' q (min (y.natAbs.factorization q) (m.natAbs.factorization q)) hp
              ((hp.pow_dvd_iff_le_factorization hY).2 (min_le_left _ _))
              ((hp.pow_dvd_iff_le_factorization hM).2 (min_le_right _ _))
            have hle := (hp.pow_dvd_iff_le_factorization hA).1 hd
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hMStrictBound]
            exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    · rw [if_pos hq]
      simp
  have h5 : Nat.Coprime (separatedValuePart a₀ y m) (residualCoordinate a₀ y m) := by
    refine Nat.coprime_of_dvd fun q hq hqS hLogLeU => ?_
    have h := (hq.dvd_iff_one_le_factorization hS0).1 hqS
    rw [hCNeAdd] at h
    rw [if_neg (not_not.2 hLogLeU)] at h
    omega
  exact ⟨h1, h2, h3, h4, h5⟩
end Arithmetic.Roth
end

/- P.M24449 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.InlRangeCondition
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
/-- 用对称两项的乘积幂控制二项式尾和。 原名 w439130.v447140.w214969。-/
private theorem binomialTailPowerBound {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    upperBinomialTail n s ≤ (4 * s * (1 - s)) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1s : 0 ≤ 1 - s := by linarith
  have hss : s ≤ 1 - s := by linarith
  have htermImpl : ∀ i ∈ Finset.range (m + 1),
      (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * s ^ (m + 1 + i) * (1 - s) ^ (m + 1 - 1 - i) ≤
        (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * (s ^ (m + 1) * (1 - s) ^ m) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpowImpl : s ^ (m + 1 + i) * (1 - s) ^ (m + 1 - 1 - i) ≤ s ^ (m + 1) * (1 - s) ^ m := by
      have hsplit : (1 - s) ^ m = (1 - s) ^ i * (1 - s) ^ (m + 1 - 1 - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [pow_add, hsplit]
      have hsi : s ^ i ≤ (1 - s) ^ i := pow_le_pow_left₀ hs0 hss i
      have hA : 0 ≤ s ^ (m + 1) := pow_nonneg hs0 _
      have hB : 0 ≤ (1 - s) ^ (m + 1 - 1 - i) := pow_nonneg h1s _
      calc s ^ (m + 1) * s ^ i * (1 - s) ^ (m + 1 - 1 - i)
          = s ^ (m + 1) * (s ^ i * (1 - s) ^ (m + 1 - 1 - i)) := by ring
        _ ≤ s ^ (m + 1) * ((1 - s) ^ i * (1 - s) ^ (m + 1 - 1 - i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsi hB) hA
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpowImpl (Nat.cast_nonneg _)
  have hRangeEqNatDegree : (∑ i ∈ Finset.range (m + 1), (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ)) ≤
      2 ^ (2 * m + 1) := by
    have hnatImpl : ∑ i ∈ Finset.range (m + 1), (2 * (m + 1) - 1).choose (m + 1 + i) ≤ 2 ^ (2 * m + 1) := by
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2]
      have hfull := Nat.sum_range_choose (2 * m + 1)
      have hr : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by ring
      rw [hr, Finset.sum_range_add] at hfull
      omega
    exact_mod_cast hnatImpl
  have hP : 0 ≤ s ^ (m + 1) * (1 - s) ^ m := mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h1s _)
  calc upperBinomialTail (m + 1) s
      ≤ ∑ i ∈ Finset.range (m + 1),
          (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * (s ^ (m + 1) * (1 - s) ^ m) := by
        unfold upperBinomialTail
        exact Finset.sum_le_sum htermImpl
    _ = (∑ i ∈ Finset.range (m + 1), (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ)) *
          (s ^ (m + 1) * (1 - s) ^ m) := by rw [Finset.sum_mul]
    _ ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) := mul_le_mul_of_nonneg_right hRangeEqNatDegree hP
    _ ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) * (2 * (1 - s)) := by
        have h2 : 1 ≤ 2 * (1 - s) := by linarith
        have h0 : 0 ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) := mul_nonneg (by positivity) hP
        nlinarith
    _ = (4 * s * (1 - s)) ^ (m + 1) := by
        have h4 : (4 : ℝ) ^ (m + 1) = 2 ^ (2 * m + 1) * 2 := by
          rw [pow_succ (2 : ℝ) (2 * m), pow_mul, pow_succ]
          norm_num
          ring
        rw [mul_pow, mul_pow, h4]
        ring
/-- 将允许指数的幂次不等式代入尾和上界。 原名 w439130.v447140.w296109。-/
theorem admissibleImpliesTail {n d : ℕ} {κ : ℝ} (h : IsRothExponentAdmissible n d κ) : BinomialAdmissible n d κ := by
  obtain ⟨hCardBound_13, hd⟩ := h
  refine ⟨hCardBound_13, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [upperBinomialTail]
  have hValueNonneg_22 : 0 < κ := by linarith
  have hs0 : 0 ≤ 1 / κ := by positivity
  have hs2Impl : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hCardBound_13
  have hI := binomialTailPowerBound hn hs0 hs2Impl
  have hq : (4 * (1 / κ) * (1 - 1 / κ)) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [pow_mul, ← div_pow]
    congr 1
    field_simp
  have hY : 0 < κ ^ (2 * n) := by positivity
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) * upperBinomialTail n (1 / κ) ≤ d * ((4 * (κ - 1)) ^ n / κ ^ (2 * n)) := by
        rw [← hq]
        exact mul_le_mul_of_nonneg_left hI hd0Impl
    _ = d * (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by rw [mul_div_assoc]
    _ ≤ 1 := by rw [div_le_one hY]; exact hd
/-- 分高阶和平方根两种情况传递指数判据。 原名 w439130.v447140.w349279。-/
theorem combineAdmissibility : SqrtToTail := by
  intro n d κ h
  rcases h with h | h
  · exact Or.inl (admissibleImpliesTail h)
  · exact Or.inr h
end Arithmetic.Roth
end

/- P.M25128 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition2
   直接导入 P.M04309、P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 指定二阶辅助坐标中必须保持非零的乘积。 原名 w439130.v447140.w593378。-/
def quadraticNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d ν : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), SquarefreeBinary d F → 3 ≤ d → 1 ≤ ν →
    (d + ν + 2) ^ 5 < p → WittDerivationOperator.GoodReduction p 1 1 F → ¬ (p : ℤ) ∣ x * y * evalPair F x y →
    ∃ (E : ℝ) (B : psIdl (ResGeo.PFC p) (commonDepth 2)),
      E ≤ (d + ν + 2) ^ 3 + Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ∧
      B ∈ smDep p (commonDepth 2) (ResGeo.PFC p) 1 (E - ((d + ν + 2) ^ 3 : ℕ)) ∧
      grpOver p (commonDepth 2) (ResGeo.PFC p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈ smDep2 p (commonDepth 2) (ResGeo.PFC p) 1 E ∧
      grpOver p (commonDepth 2) (ResGeo.PFC p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈
        orderIdeal p (ResGeo.PFC p) (commonDepth 2) 2 (wittBinary p 2 F) ν ∧
      ev (ResGeo.PFC p) (commonDepth 2) (wittVec2 p (ResGeo.PFC p) ![x, y])
        (grpOver p (commonDepth 2) (ResGeo.PFC p) (X 1) ^ ((d + ν + 2) ^ 3) * B) ≠ 0
/-- 对选定 Witt 向量代入辅助多项式要求取值为零。 原名 w439130.v447140.w314367。-/
def polynomialAtWittZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : ValueVariables R → ℤ)
    (P : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n), 1 ≤ n → (∀ j, eval z (valueRelations F R j) = 0) →
    P ∈ sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) * smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k →
    ev (ResGeo.PFC p) (fun _ : ValueVariables R => n) (wittVec2 p (ResGeo.PFC p) z) P = 0
/-- 规定二元 Witt 坐标下的滤过层约束。 原名 w439130.v447140.w684316。-/
def binaryWittMembership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (A : psIdl (ResGeo.PFC p) (commonDepth n)),
    ev (ResGeo.PFC p) (fun _ : ValueVariables (r ^ 2 + 1) => n) (wittVec2 p (ResGeo.PFC p) (encodedPoint r F x y))
      (liftCarrierVariables p n (r ^ 2 + 1) A) = ev (ResGeo.PFC p) (commonDepth n) (wittVec2 p (ResGeo.PFC p) ![x, y]) A
/-- 将导数、非零性与参数条件合成二阶的多项式判据。 原名 w439130.v447140.w510937。-/
def quadraticTransfer : Prop :=
  WittDerivationOperator.BadPrimeBound → quadraticNonvanishing → homogeneousImageCondition → specializedImageCondition → derivativeImageCondition → polynomialAtWittZero → binaryWittMembership → truncatedExponentBound → exceptionalDivisor → multiplicityGroups →
    axisDivisibility → ∀ (d k r ν e h : ℕ), 3 ≤ d → 3 ≤ ν → (d + ν + 2) ^ 5 ≤ k → 8 * d * (d + 1) ≤ k → 2 ≤ r →
      (r ^ 2 + 1) * ((d + ν + 2) ^ 3 + e) ≤ k → Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e →
      LocalHeightCriterion 2 d k r ((d + ν + 2) ^ 3) h e ν
/-- 规定二阶见证所需的阶乘下界、整数范围和平方根约束。 原名 w439130.v447140.w709098。-/
def quadraticParameterBounds : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ h e ν : ℕ, HeightParameterBounds 2 d (integerBudget 2 d t) (groupingScale 2 d t) ((d + ν + 2) ^ 3) h e ν (κ + 1 / ((t : ℝ) + 1))
        (1 / ((t : ℝ) + 1)) ∧
      3 ≤ ν ∧ (d + ν + 2) ^ 5 ≤ integerBudget 2 d t ∧ 8 * d * (d + 1) ≤ integerBudget 2 d t ∧
      Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e
/-- 从二阶判据的各项输入导出所需的参数选择。 原名 w439130.v447140.w517268。-/
theorem deduceQuadraticParameters (hN : quadraticParameterBounds) (hA : quadraticTransfer) (hB : WittDerivationOperator.BadPrimeBound) (hR : quadraticNonvanishing)
    (hS : homogeneousImageCondition) (hY : specializedImageCondition) (hE : derivativeImageCondition) (hZImpl : polynomialAtWittZero) (hM : binaryWittMembership) (h1 : truncatedExponentBound)
    (h2 : exceptionalDivisor) (h3 : multiplicityGroups) (h4 : axisDivisibility) : selectQuadraticParameters := by
  intro d t hd κ hκ hβ
  obtain ⟨h, e, ν, hG, hν, h5, h8Impl, he⟩ := hN d t hd κ hκ hβ
  exact ⟨_, h, e, ν, hG, hA hB hR hS hY hE hZImpl hM h1 h2 h3 h4 d _ _ ν e h hd hν h5 h8Impl hG.2.2.2.2.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.2.2.2.2.1 he⟩
end Arithmetic.Roth
end
end

/- P.M28862 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinCondition
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
/-- 分类比较截断值与原重数，并控制分组余量。 原名 w439130.v447140.w799232。-/
theorem exponentTruncation : truncatedExponentBound := by
  intro n r v hn hr hnr hvAux
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hValuationLeOne : (0 : ℝ) ≤ n * v / r := by positivity
  by_cases h : v ≤ r ^ 2
  · have hk : valuationStep r v = 1 := by rw [valuationStep, if_pos h]
    have he : valuationBucket r v = v := by rw [valuationBucket, hk, Nat.div_one]
    refine ⟨by rw [he]; exact h, by  rw [hk, he, one_mul], ?_⟩
    rw [hk, he, one_mul, ← tsub_tsub_eq_min v (n - 1), Nat.cast_sub (Nat.sub_le v (n - 1))]
    linarith
  · push_neg at h
    obtain ⟨k, hLogHeight_12⟩ : ∃ k, k = v / r := ⟨_, rfl⟩
    have hk : valuationStep r v = k := by rw [valuationStep, if_neg (not_le.mpr h), hLogHeight_12]
    have hdm : r * k + v % r = v := by rw [hLogHeight_12]; exact Nat.div_add_mod v r
    have hmodImpl : v % r < r := Nat.mod_lt v (by omega)
    have hrrImpl : r * r ≤ v := by nlinarith
    have hrk : r ≤ k := by
      rw [hLogHeight_12]; exact (Nat.le_div_iff_mul_le (by omega)).2 hrrImpl
    have hlo : r * k ≤ v := by omega
    have hhi : v < (r + 1) * k := by nlinarith
    have he : valuationBucket r v = r := by
      rw [valuationBucket, hk]
      have hk0Impl : 0 < k := by omega
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hk0Impl).2 hhi)
      · exact (Nat.le_div_iff_mul_le hk0Impl).2 hlo
    have hrv : r ≤ v := by nlinarith
    have hminImpl : min v (n - 1) = n - 1 := min_eq_right (by omega)
    refine ⟨by rw [he]; nlinarith, by rw [hk, he, mul_comm]; exact hlo, ?_⟩
    rw [hk, he, hminImpl, Nat.cast_mul, Nat.cast_sub (show n - 1 ≤ r by omega), Nat.cast_sub hn, Nat.cast_one]
    have hv' : (v : ℝ) = r * k + (v % r : ℕ) := by exact_mod_cast hdm.symm
    have hs : ((v % r : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hmodImpl
    have hPowIdentity_282 : (r : ℝ) ≤ k := by exact_mod_cast hrk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hScIdentity_5 : (r : ℝ) * k ≤ v := by exact_mod_cast hlo
    have hnk : (n : ℝ) * k ≤ n * v / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left hScIdentity_5 (by linarith : (0 : ℝ) ≤ n)]
    nlinarith
end Arithmetic.Roth
end

/- P.M39392 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.DepSubfield
   直接导入 P.M04309、Q.M31110。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 展开 Witt 向量移位算子的迭代关系。 原名 w439130.v447140.w656032。-/
theorem verschiebungIteration {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (w : WittVector p R) (c : ℕ) :
    ∃ z : WittVector p R, (WittVector.verschiebung w) ^ c = (⇑WittVector.verschiebung)^[c] z := by
  induction c with
  | zero => exact ⟨1, by simp⟩
  | succ c ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(⇑WittVector.frobenius)^[1] z * (⇑WittVector.frobenius)^[c] w, ?_⟩
    rw [pow_succ, hz]
    have h1 : WittVector.verschiebung w = (⇑WittVector.verschiebung)^[1] w := rfl
    rw [h1, WittVector.iterate_verschiebung_mul]
/-- 以移位和素数幂关系核对分层坐标理想条件。 原名 w439130.v447140.w321899。-/
theorem verifyCoordinateIdeal : coordinateIdealCondition := by
  intro p _ ι _ _ dep i i' e j hj hje
  set x₀ : psIdl (ResGeo.PFC p) dep := X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : inrE dep) with hx₀
  set U := aevalId p dep (ResGeo.PFC p) i with hU
  set U' := aevalId p dep (ResGeo.PFC p) i' with hU'
  set a := WittVector.teichmuller p x₀ with ha
  set b := U - a with hb
  have hU0Impl : U.coeff 0 = x₀ := by
    simp [hU, aevalId, WittVector.coeff_mk, lt_of_le_of_lt (Nat.zero_le j) hj, hx₀]
  have hb0Impl : ∀ k < 1, b.coeff k = 0 := by
    intro k hk
    obtain rfl : k = 0 := by omega
    have h := WittVector.add_coeff_zero b a
    rw [hb, sub_add_cancel, hU0Impl, ha, WittVector.teichmuller_coeff_zero] at h
    rw [hb]
    linear_combination -h
  have hbV : b = WittVector.verschiebung (b.shift 1) := WittVector.eq_iterate_verschiebung hb0Impl
  obtain ⟨z, hz⟩ := verschiebungIteration (b.shift 1) (j + 1)
  have hEqInProof_35 : WittVector.truncate (j + 1) b ^ (j + 1) = 0 := by
    rw [← map_pow, hbV, hz]
    exact (WittVector.mem_ker_truncate (j + 1) _).2 fun k hk =>
      WittVector.iterate_verschiebung_coeff_eq_zero _ hk
  have hmem : WittVector.truncate (j + 1) U ^ e ∈
      Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
    have hsplit : WittVector.truncate (j + 1) U =
        WittVector.truncate (j + 1) a + WittVector.truncate (j + 1) b := by
      rw [← map_add, hb, add_sub_cancel]
    have hk : e - j + (j + 1) ≤ e + 1 := by omega
    have hb' : WittVector.truncate (j + 1) b ^ (j + 1) ∈
        Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
      rw [hEqInProof_35]; exact Ideal.zero_mem _
    rw [hsplit]
    exact Ideal.add_pow_mem_of_pow_mem_of_le _ (Ideal.subset_span rfl) hb' hk
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.1 hmem
  obtain ⟨Z, hZImpl⟩ := WittVector.truncate_surjective (p := p) (n := j + 1) (R := psIdl (ResGeo.PFC p) dep) (Y * WittVector.truncate (j + 1) U')
  have key : WittVector.truncate (j + 1) (U ^ e * U') = WittVector.truncate (j + 1) (a ^ (e - j) * Z) := by
    rw [map_mul, map_mul, map_pow, map_pow, ← hY, hZImpl]; ring
  have hc : (U ^ e * U').coeff j = (a ^ (e - j) * Z).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using h
  rw [hc, ha, ← map_pow, WVD.wittEqCoeff]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ⟨1, ?_⟩)
  rw [mul_one, ← pow_mul]
end Arithmetic.Roth
end
end

/- P.M41514 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HaveICharP
   直接导入 P.M04309。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 算出指定坐标在剩余域中的零层系数。 原名 w439130.v447140.w806616。-/
private theorem reductionAtZero (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ) (l : ι) :
    ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z)
      ((aevalId p (fun _ : ι => n) (ResGeo.PFC p) l).coeff 0) = (z l : ResGeo.PFC p) := by
  have hu : (aevalId p (fun _ : ι => n) (ResGeo.PFC p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : inrE (fun _ : ι => n)) := by
    simp only [aevalId, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans (map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) (z l))
/-- 由坐标约化的非零性验证整项不消失。 原名 w439130.v447140.w725912。-/
theorem nonzeroAfterReduction : nonzeroChartCondition := by
  intro p _ n r H F x y hn hxy
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  rw [map_pow, map_mul, grpOver, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    reductionAtZero p n hn, reductionAtZero p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (encodedPoint r F x y (Sum.inl 0) : ResGeo.PFC p) * (encodedPoint r F x y (Sum.inl 1) : ResGeo.PFC p) =
      ((x * y : ℤ) : ResGeo.PFC p) := by
    simp [encodedPoint]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p (x * y)).1 h0)
end Arithmetic.Roth
end
end

/- P.M43862 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HaveICharP2
   直接导入 P.M29490。-/
section
noncomputable section
namespace Arithmetic.Roth.SumPairWittMulTheory
open APF APF.PPM.WCP MvPolynomial
section ContainsSpecialLinearTopCondition
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n : ℕ}
/-- 根据指数和下界将相应乘积送入理想。 原名 w439130.v447140.w634088.w138237。-/
theorem idealFromExponentSum {d : ℕ} (f : WittVector p S) (N : ℕ) (v : Fin d → S)
    (hvAux : ∀ i k, i ≠ k → v i * v k ∈ weightIdeal n f N) :
    ∀ (s : ℕ) (e : Fin d → ℕ), 2 * s ≤ ∑ i, e i → (∀ i, e i + s ≤ ∑ i, e i) →
      ∏ i, v i ^ e i ∈ weightIdeal n f (s * N) := by
  intro s
  induction s with
  | zero => intro e _ _; rw [zero_mul]; exact weightZeroMem _ _
  | succ s ih =>
    intro e h2 hmax
    classical
    obtain ⟨i0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := e) (by omega)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ e ⟨i0, Finset.mem_univ _⟩
    have hrestImpl := Finset.sum_erase_add Finset.univ e (Finset.mem_univ i)
    obtain ⟨k, hk, hk0Impl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ.erase i) (f := e)
      (by have := hmax i; omega)
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have mvPolynomialOptionEquivPolynomial : 1 ≤ e k := Nat.one_le_iff_ne_zero.mpr hk0Impl
    have heiImpl : 1 ≤ e i := le_trans mvPolynomialOptionEquivPolynomial (hi k (Finset.mem_univ k))
    set e' : Fin d → ℕ := fun m => e m - (if m = i then 1 else 0) - (if m = k then 1 else 0) with heImpl
    have hsplit : ∀ m, e m = e' m + (if m = i then 1 else 0) + (if m = k then 1 else 0) := by
      intro m
      simp only [heImpl]
      by_cases h1 : m = i
      · have h2 : m ≠ k := fun h => hki (h ▸ h1)
        have : 1 ≤ e m := h1 ▸ heiImpl
        rw [if_pos h1, if_neg h2]; omega
      · by_cases h2 : m = k
        · have : 1 ≤ e m := h2 ▸ mvPolynomialOptionEquivPolynomial
          rw [if_neg h1, if_pos h2]; omega
        · rw [if_neg h1, if_neg h2]; omega
    have hsum : ∑ m, e m = ∑ m, e' m + 1 + 1 := by
      rw [Finset.sum_congr rfl fun m _ => hsplit m, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hprodImpl : ∏ m, v m ^ e m = (v i * v k) * ∏ m, v m ^ e' m := by
      have h : ∀ m, v m ^ e m =
          v m ^ e' m * ((if m = i then v m else 1) * (if m = k then v m else 1)) := by
        intro m
        rw [hsplit m, pow_add, pow_add, mul_assoc]
        congr 2 <;> split_ifs <;> simp
      rw [Finset.prod_congr rfl fun m _ => h m, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true]
      ring
    have h2' : 2 * s ≤ ∑ m, e' m := by omega
    have hmax' : ∀ m, e' m + s ≤ ∑ m, e' m := by
      intro m
      have hm := hsplit m
      have hmm := hmax m
      by_cases h1 : m = i
      · have h2 : m ≠ k := fun h => hki (h ▸ h1)
        rw [if_pos h1, if_neg h2] at hm; omega
      · by_cases h2 : m = k
        · rw [if_neg h1, if_pos h2] at hm; omega
        · rw [if_neg h1, if_neg h2] at hm
          have h3 : e m + e i + e k ≤ ∑ x, e x := by
            have hsub : ({m, i, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset (f := e) hsub
            rwa [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair hki.symm, ← add_assoc] at this
          have := hi m (Finset.mem_univ m)
          omega
    rw [hprodImpl, show (s + 1) * N = N + s * N by ring]
    exact idealMul f (hvAux i k hki.symm) (ih e' h2' hmax')
/-- 将固定次数的项写成各生成元幂的乘积。 原名 w439130.v447140.w634088.w813417。-/
theorem productPowerExpansion {d : ℕ} (w : Fin d → S) (M : ℕ) :
    (∑ i, w i) ^ M ∈ Ideal.span {z | ∃ e : Fin d → ℕ, ∑ i, e i = M ∧ z = ∏ i, w i ^ e i} := by
  classical
  induction M with
  | zero => exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ M ih =>
    rw [pow_succ, Finset.mul_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    refine Submodule.span_induction (p := fun z _ =>
      z * w i ∈ Ideal.span {z | ∃ e : Fin d → ℕ, ∑ i, e i = M + 1 ∧ z = ∏ i, w i ^ e i}) ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨e, he, rfl⟩
      refine Ideal.subset_span ⟨e + Pi.single i 1, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, he]
      · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, pow_zero]) (by simp),
          Pi.single_eq_same, pow_one]
    · simp
    · intro x y _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
    · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h
end ContainsSpecialLinearTopCondition
/-- 从指标总数推出理想中的隶属条件。 原名 w439130.v447140.w634088.w132084。-/
theorem idealMembershipCount {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S] {ι : Type}
    [DecidableEq ι] (a b : ι → K) (x y : S) (s : Finset ι) (hs : s.Nonempty)
    (hab : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → a i * b k - a k * b i ≠ 0) :
    y ^ (s.card - 1) ∈ Ideal.span ((fun i => ∏ k ∈ s.erase i,
      (algebraMap K S (a k) * x + algebraMap K S (b k) * y)) '' (s : Set ι)) := by
  revert hs hab
  refine Finset.induction_on s (fun hs => absurd hs Finset.not_nonempty_empty) ?_
  intro c s hc ih hs hab
  set L : ι → S := fun k => algebraMap K S (a k) * x + algebraMap K S (b k) * y with hL
  rcases s.eq_empty_or_nonempty with rfl | hNeInProof
  · refine Ideal.subset_span ⟨c, by simp, ?_⟩
    simp
  have ih' := ih hNeInProof fun i hi k hk hik => hab i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk) hik
  have hcard : (insert c s).card - 1 = s.card - 1 + 1 := by
    have h1 : (insert c s).card = s.card + 1 := by simp [hc]
    have := Finset.card_pos.mpr hNeInProof
    omega
  rw [hcard, pow_succ']
  refine Submodule.span_induction (p := fun z _ => y * z ∈ Ideal.span ((fun i => ∏ k ∈ (insert c s).erase i, L k) ''
    ((insert c s : Finset ι) : Set ι))) ?_ ?_ ?_ ?_ ih'
  · rintro _ ⟨i, hi, rfl⟩
    have hi : i ∈ s := hi
    have hci : c ≠ i := fun h => hc (h ▸ hi)
    have hdetImpl : a i * b c - a c * b i ≠ 0 :=
      hab i (Finset.mem_insert_of_mem hi) c (Finset.mem_insert_self c s) hci.symm
    have key : algebraMap K S (a i) * L c - algebraMap K S (a c) * L i = algebraMap K S (a i * b c - a c * b i) * y := by
      simp only [hL, map_sub, map_mul]
      ring
    have h1 : L c * ∏ k ∈ s.erase i, L k = ∏ k ∈ (insert c s).erase i, L k := by
      rw [Finset.erase_insert_of_ne hci, Finset.prod_insert (fun h => hc (Finset.mem_of_mem_erase h))]
    have h2 : L i * ∏ k ∈ s.erase i, L k = ∏ k ∈ (insert c s).erase c, L k := by
      rw [Finset.erase_insert hc, Finset.mul_prod_erase s L hi]
    have hy : y * ∏ k ∈ s.erase i, L k = algebraMap K S (a i * b c - a c * b i)⁻¹ *
        (algebraMap K S (a i) * (L c * ∏ k ∈ s.erase i, L k) -
          algebraMap K S (a c) * (L i * ∏ k ∈ s.erase i, L k)) := by
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, key, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdetImpl,
        map_one, one_mul]
    show y * ∏ k ∈ s.erase i, L k ∈ _
    rw [hy, h1, h2]
    refine Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, ?_, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, ?_, rfl⟩)))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self c s)
  · simp
  · intro u v _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r u _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
/-- Witt 向量有限积的零层系数等于各零层系数之积。 原名 w439130.v447140.w634088.v271242。-/
theorem zeroCoefficientProduct {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → WittVector p S) : (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  refine Finset.induction_on s (by simp) fun c s hc ih => ?_
  rw [Finset.prod_insert hc, Finset.prod_insert hc, WittVector.mul_coeff_zero, ih]
end Arithmetic.Roth.SumPairWittMulTheory
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial SumPairWittMulTheory
/-- 对特征 p 的各项使用支集与理想估计。 原名 w439130.v447140.w519439。-/
theorem proveWittIdealCondition : CombineLinearFactors := by
  intro p _ n d t α β Q _ hn hd _ hind _ hQ
  classical
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  haveI : CharP (psIdl (ResGeo.PFC p) (commonDepth n)) p :=
    charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n))).injective p
  have hn0Impl : 0 < n := hn
  obtain ⟨l, hl⟩ : ∃ l : Fin d → WittVector p (psIdl (ResGeo.PFC p) (commonDepth n)),
      l = fun i => wittLinear p n (α i) (β i) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin d → WittVector p (psIdl (ResGeo.PFC p) (commonDepth n)),
      ∀ i, U i = ∏ k ∈ Finset.univ.erase i, l k := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin d → psIdl (ResGeo.PFC p) (commonDepth n), ∀ i, u i = (U i).coeff 0 := ⟨_, fun _ => rfl⟩
  have hFUImpl : ∀ i, l i * U i = ∏ i, l i := by
    intro i; rw [hU i]; exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hQ' : ∀ i, Q ∈ weightIdeal n (l i) (t * p ^ (n - 1)) := by
    intro i; rw [← orderIdealAsWeight hn, hl]; exact hQ i
  have hgoal : ∏ i, wittLinear p n (α i) (β i) = ∏ i, l i := by rw [hl]
  rw [hgoal, orderIdealAsWeight hn]
  have htrImpl : ∀ i, u i ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ weightIdeal n (∏ i, l i) (t * p ^ (n - 1)) := by
    intro i
    have := liftFactorIdeal hn (l i) (U i) t (hQ' i)
    rwa [hFUImpl i, ← hu i] at this
  have pairInProof_27 : ∀ i k, i ≠ k → u i ^ p ^ (n - 1) * u k ^ p ^ (n - 1) ∈ weightIdeal n (∏ i, l i) (p ^ (n - 1)) := by
    intro i k hik
    have injRingHom : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    have hW : U i * U k = (∏ i, l i) * ∏ m ∈ (Finset.univ.erase i).erase k, l m := by
      rw [hU i, ← Finset.mul_prod_erase _ _ injRingHom, ← hFUImpl k]
      ring
    rw [← mul_pow, hu i, hu k, ← WittVector.mul_coeff_zero, hW, WittVector.mul_coeff_zero, mul_pow]
    exact Ideal.mul_mem_right _ _ (by simpa using coordinatePowerMem (n := n) (∏ i, l i) hn0Impl (p ^ (n - 1)))
  have hAlgebraMapNeZero : ∀ i, (l i).coeff 0 =
      algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n)) ((α i).coeff 0) * X ⟨((0 : Fin 2), 0), hn0Impl⟩ +
        algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n)) ((β i).coeff 0) * X ⟨((1 : Fin 2), 0), hn0Impl⟩ := by
    intro i
    rw [hl]
    simp only [wittLinear, aevalId, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.map_coeff,
      WittVector.coeff_mk]
    simp [commonDepth, hn0Impl]
  have hEqInProof_34 : grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) = X ⟨((1 : Fin 2), 0), hn0Impl⟩ ^ p ^ (n - 1) := by
    simp [grpOver, aevalId, hn0Impl]
  have hdetImpl : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ k ∈ (Finset.univ : Finset (Fin d)), i ≠ k →
      (α i).coeff 0 * (β k).coeff 0 - (α k).coeff 0 * (β i).coeff 0 ≠ 0 := by
    intro i _ k _ hik
    have hsub : ∀ x y : WittVector p (ResGeo.PFC p), (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y => by
      rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]
    have := hind i k hik
    rwa [hsub, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at this
  have hbasis := idealMembershipCount (S := psIdl (ResGeo.PFC p) (commonDepth n)) (fun i => (α i).coeff 0)
    (fun i => (β i).coeff 0) (X ⟨((0 : Fin 2), 0), hn0Impl⟩) (X ⟨((1 : Fin 2), 0), hn0Impl⟩) Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hdetImpl
  rw [Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.image_univ] at hbasis
  have hgen : (fun i => ∏ k ∈ Finset.univ.erase i,
      (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n)) ((α k).coeff 0) * X ⟨((0 : Fin 2), 0), hn0Impl⟩ +
        algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n)) ((β k).coeff 0) * X ⟨((1 : Fin 2), 0), hn0Impl⟩)) = u := by
    funext i
    rw [hu i, hU i, zeroCoefficientProduct]
    exact Finset.prod_congr rfl fun k _ => (hAlgebraMapNeZero k).symm
  rw [hgen] at hbasis
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hbasis
  have hy : grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ (d - 1) = ∑ i, r i ^ p ^ (n - 1) * u i ^ p ^ (n - 1) := by
    rw [hEqInProof_34, pow_right_comm, ← hr, sum_pow_char_pow]
    simp only [smul_eq_mul, mul_pow]
  have hmonImpl : ∀ e : Fin d → ℕ, ∑ i, e i = (n + 2) * (t + 1) →
      (∏ i, (u i ^ p ^ (n - 1)) ^ e i) * Q ∈ weightIdeal n (∏ i, l i) (t * p ^ (n - 1)) := by
    intro e he
    obtain ⟨c, hc⟩ : ∃ c, c = n * (t + 1) := ⟨_, rfl⟩
    have hM : (n + 2) * (t + 1) = c + 2 * t + 2 := by rw [hc]; ring
    rw [hM] at he
    by_cases hbig : ∃ i, c ≤ e i
    · obtain ⟨i, hi⟩ := hbig
      have hsplit : (u i ^ p ^ (n - 1)) ^ e i =
          (u i ^ p ^ (n - 1)) ^ (e i - c) * u i ^ (n * p ^ (n - 1) * (t + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        rw [show n * p ^ (n - 1) * (t + 1) = p ^ (n - 1) * c by rw [hc]; ring, ← mul_add, Nat.sub_add_cancel hi]
      have hreImpl : (∏ k, (u k ^ p ^ (n - 1)) ^ e k) * Q =
          ((u i ^ p ^ (n - 1)) ^ (e i - c) * ∏ k ∈ Finset.univ.erase i, (u k ^ p ^ (n - 1)) ^ e k) *
            (u i ^ (n * p ^ (n - 1) * (t + 1)) * Q) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k => (u k ^ p ^ (n - 1)) ^ e k) (Finset.mem_univ i)]
        rw [hsplit]
        ring
      rw [hreImpl]
      exact Ideal.mul_mem_left _ _ (htrImpl i)
    · push_neg at hbig
      refine Ideal.mul_mem_right _ _ (idealFromExponentSum (∏ i, l i) (p ^ (n - 1))
        (fun i => u i ^ p ^ (n - 1)) pairInProof_27 t e (by omega) fun i => ?_)
      have := hbig i
      omega
  rw [mul_assoc (d - 1), pow_mul, hy]
  refine Submodule.span_induction (p := fun z _ => z * Q ∈ weightIdeal n (∏ i, l i) (t * p ^ (n - 1))) ?_ ?_ ?_ ?_
    (productPowerExpansion (fun i => r i ^ p ^ (n - 1) * u i ^ p ^ (n - 1)) ((n + 2) * (t + 1)))
  · rintro _ ⟨e, he, rfl⟩
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hmonImpl e he)
  · simp
  · intro x y _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro a x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a h
end Arithmetic.Roth
end
end

/- P.M48432 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.CardVolumeCondition
   直接导入 P.M64716。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 用放大的加权单纯形与切片体积约束整数格点计数。 原名 w439130.v447140.w508259。-/
def WeightedSimplexCover : Prop :=
  ∀ (N : ℕ) (w : Fin N → ℝ) (X : Finset (Fin N)) (E V : ℝ), (∀ j, 0 < w j) →
    (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal ≤
      ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.ncard : ℝ) ∧
    ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.ncard : ℝ) ≤
      (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j}).toReal
/-- 给出正权单纯形的体积与维数阶乘及权乘积的关系。 原名 w439130.v447140.w409693。-/
def WeightedSimplexVolume : Prop :=
  ∀ (n : ℕ) (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (E V : ℝ), 1 ≤ n → (∀ j, 0 < w j) →
    X.card = n → 0 < E → 0 ≤ V → V ≤ E →
    (MeasureTheory.volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧
        ∑ j ∈ X, w j * u j < V}).toReal =
      E ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ j, w j) * upperBinomialTail n (V / E) ∧
    (MeasureTheory.volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal =
      E ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ j, w j)
end Arithmetic.Roth
end
end

/- P.M49727 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.MvPolynomialMapX
   直接导入 P.M04309。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 将单项式支集的权重约束写成滤过子模的隶属关系。 原名 w439130.v447140.w620100。-/
private theorem supportToFilteredSubmodule {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {Q : psIdl (ResGeo.PFC p) dep}
    {γ γ' : ℝ} (h : Q ∈ smDep p dep (ResGeo.PFC p) 1 γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep (ResGeo.PFC p) 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
/-- 在各方向深度相同的情形下给出子模界。 原名 w439130.v447140.w786542。-/
private theorem constantDepthMembership {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (l : ι) : grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X l) ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 1 := by
  have h := grpDep (p := p) (K := ResGeo.PFC p) (dep := fun _ : ι => n) (fun _ => hn)
    (isHomogeneous_X (ResGeo.PFC p) l)
  exact depIffSupp.2 fun a ha => (depIffSupp2.1 h a ha).trans_le (by norm_num)
/-- 对子域中的坐标限制保持相应权重的支集条件。 原名 w439130.v447140.w294949。-/
private theorem restrictedCoordinates {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k l : ℕ}
    (hn : 1 ≤ n) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (j : κ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ev (ResGeo.PFC p) (fun _ : κ => n) r (grpOver p (fun _ : κ => n) (ResGeo.PFC p) (X j)) ^ l ∈
      sm15 p (ResGeo.PFC p) n k r := by
  have h := grpDep (p := p) (K := ResGeo.PFC p) (dep := fun _ : κ => n) (fun _ => hn)
    ((isHomogeneous_X (ResGeo.PFC p) j).pow l)
  refine Submodule.mem_map.2 ⟨grpOver p (fun _ : κ => n) (ResGeo.PFC p) (X j ^ l), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine depIffSupp3.2 fun a ha => ?_
    rw [depIffSupp2.1 h a ha, one_mul]
    exact_mod_cast hl
  · refine depIffSupp.2 fun a ha => ?_
    rw [depIffSupp2.1 h a ha, one_mul]
    exact_mod_cast hlk
  · rw [AlgHom.toLinearMap_apply, map_pow, map_pow]
/-- 展开扩张指标上的坐标分组求值。 原名 w439130.v447140.w976126。-/
private theorem groupedCoordinates {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 2) ℤ) :
    ev (ResGeo.PFC p) (fun _ : RelationIndex R => n) (specializeCarrier p n R F)
        (grpOver p (fun _ : RelationIndex R => n) (ResGeo.PFC p) (X (Sum.inl 1))) =
      grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 1)) -
        grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 3)) *
          grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 4)) := by
  have h0 : 0 < n := hn
  have hrel : specializeCarrier p n R F (Sum.inl 1) =
      aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (Sum.inl 1) -
        aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (Sum.inl 3) *
          aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (Sum.inl 4) := by
    simp [specializeCarrier, valueRelations]
  have hX : (aevalId p (fun _ : RelationIndex R => n) (ResGeo.PFC p) (Sum.inl 1)).coeff 0 =
      X (⟨(Sum.inl 1, 0), h0⟩ : inrE fun _ : RelationIndex R => n) := by
    simp only [aevalId, WittVector.coeff_mk, h0, dite_true]
    rfl
  have logHeightLeFinrank : ∀ q : ℕ, ev (ResGeo.PFC p) (fun _ : RelationIndex R => n) (specializeCarrier p n R F)
      (X (⟨(Sum.inl 1, 0), h0⟩ : inrE fun _ : RelationIndex R => n) ^ q) =
        WittVector.constantCoeff (specializeCarrier p n R F (Sum.inl 1)) ^ q := fun q =>
    (map_pow _ _ q).trans (congrArg (· ^ q) (depEqCoeff _ _))
  simp only [grpOver, aeval_X]
  rw [hX]
  refine (logHeightLeFinrank _).trans ?_
  rw [hrel, map_sub, map_mul, sub_pow_char_pow, mul_pow]
  rfl
/-- 证明分组后的多项式像仍受给定滤过层控制。 原名 w439130.v447140.w653976。-/
private theorem groupedImageInSubmodule {p : ℕ} [Fact p.Prime] {n k R K : ℕ} (F : MvPolynomial (Fin 2) ℤ)
    {B : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n} (hn : 1 ≤ n) (hKBound_3 : K ≤ k)
    (hB : B ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 ((k - K : ℕ) : ℝ)) :
    grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 1)) ^ K * B ∈
      (Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 3)) ^ K} ⊔
        sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F)) * smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k := by
  set y := grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 1)) with hy
  set a := grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 3)) with ha
  set b := grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 4)) with hb
  set ρ := ev (ResGeo.PFC p) (fun _ : RelationIndex R => n) (specializeCarrier p n R F)
    (grpOver p (fun _ : RelationIndex R => n) (ResGeo.PFC p) (X (Sum.inl 1))) with hρ
  have hLamBound_4 : ρ = y - a * b := groupedCoordinates hn F
  have hab : a * b = -ρ + y := by
    rw [hLamBound_4]
    ring
  have hidAux : y ^ K * B = a ^ K * (b ^ K * B) - ∑ m ∈ Finset.range K,
      ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
    have h1 : a ^ K * (b ^ K * B) = (-ρ + y) ^ K * B := by rw [← hab, mul_pow, mul_assoc]
    have h2 : ∀ m ∈ Finset.range K, (-ρ) ^ (m + 1) * y ^ (K - (m + 1)) * (K.choose (m + 1) : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n) * B =
        ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
      intro m _
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, add_pow, Finset.sum_range_succ', add_mul, Finset.sum_mul, ← Finset.sum_congr rfl h2]
    simp
  rw [hidAux]
  refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (supportToFilteredSubmodule (mulDep (powDep (constantDepthMembership hn _) K) hB) ?_)) (Submodule.sum_mem _ fun m hm => ?_)
  · rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K + (k - K) ≤ k)
  · have hMinpolyIdentity := Finset.mem_range.1 hm
    refine zsmul_mem (Submodule.mul_mem_mul (Submodule.mem_sup_right
      (restrictedCoordinates hn (specializeCarrier p n R F) (Sum.inl 1) (by omega) (by omega)))
      (supportToFilteredSubmodule (mulDep (powDep (constantDepthMembership hn _) _) hB) ?_)) _
    rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K - (m + 1) + (k - K) ≤ k)
/-- 把变量的像逐项代入，得到素特征下的特化条件。 原名 w439130.v447140.w206180。-/
theorem specializePrimePolynomial : specializedImageCondition := by
  intro p _ n k R K F B hn hKBound_3 hB
  simp only [MvPolynomial.map_X]
  exact groupedImageInSubmodule F hn hKBound_3 hB
end Arithmetic.Roth
end
end

/- P.M50060 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.KeyMvPolynomial
   直接导入 P.M04309、P.M94467。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 用二元式的系数绝对值和及坐标上界控制取值。 原名 w439130.v447140.w894624。-/
theorem binaryValueUpper {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) {x y : ℤ} {X : ℝ}
    (hx : |(x : ℝ)| ≤ X) (hy : |(y : ℝ)| ≤ X) : |(evalPair F x y : ℝ)| ≤ formMass F * X ^ d := by
  unfold evalPair formMass
  rw [eval_eq', Finset.sum_mul]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hdegImpl : a.degree = d := by
    by_contra h
    exact (mem_support_iff.mp ha) (hF.coeff_eq_zero h)
  rw [← hdegImpl, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  fin_cases i
  · simpa using hx
  · simpa using hy
/-- 将取值估计与正尺度关系合并，给出特征零条件。 原名 w439130.v447140.w667213。-/
theorem charZeroFromSize {d k Q R : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hdk : d ≤ k)
    (aevalCoeff_5 : R ≤ k) (hk : 2 ≤ k) (hL : 1 ≤ formMass F) (hQ : (Q : ℝ) * Real.log (formMass F) ≤ J) (j : RelationIndex R) :
    CharZeroH k Q J (valueRelations F R j) := by
  have hJImpl : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL)) hQ
  have small : ∀ P : MvPolynomial (ValueVariables R) ℤ, P.totalDegree ≤ k → (∀ a, |P.coeff a| ≤ 1) →
      CharZeroH k Q J P := fun P hP hc => ⟨hP, fun a => by
        rw [Liouville.smallLogHeight (hc a), mul_zero]
        exact hJImpl⟩
  have diff : ∀ s t : ValueVariables R →₀ ℕ, s ≠ t → ∀ a,
      |(monomial s (1 : ℤ) - monomial t 1).coeff a| ≤ 1 := by
    intro s t hst a
    rw [coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans h2.symm) hst | simp
  have hXm : ∀ i : ValueVariables R, (X i : MvPolynomial (ValueVariables R) ℤ) = monomial (Finsupp.single i 1) 1 :=
    fun _ => rfl
  rcases j with j | e
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have h0 : valueRelations F R (Sum.inl 0) = X (Sum.inl 2) - rename (originalIndex R) F := rfl
      rw [h0]
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        ((totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk))), fun a => ?_⟩
      have hinj : Function.Injective (originalIndex R) := by
        intro i i' h
        simpa [originalIndex] using h
      have hc : |(((X (Sum.inl 2) - rename (originalIndex R) F : MvPolynomial (ValueVariables R) ℤ).coeff a : ℤ) : ℝ)|
          ≤ formMass F := by
        rw [coeff_sub, coeff_X]
        by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (originalIndex R) = a
        · obtain ⟨u, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          have hr : (Sum.inl 2 : ValueVariables R) ∉ Set.range (originalIndex R) := by
            rintro ⟨i, hi⟩
            fin_cases i <;> simp [originalIndex] at hi
          have hNeInProof : Finsupp.single (Sum.inl 2 : ValueVariables R) 1 ≠ u.mapDomain (originalIndex R) := by
            intro h'
            have := congrArg (fun f => f (Sum.inl 2)) h'
            simp [Finsupp.mapDomain_of_notMem_range _ _ hr] at this
          simp only [hNeInProof, ↓reduceIte, zero_sub, Int.cast_neg, abs_neg]
          exact Liouville.singleCoeffBound F u
        · push Not at h
          rw [coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), sub_zero]
          split_ifs
          · simpa using hL
          · simpa using Liouville.massNonnegative F
      have h1 := Liouville.logHeightUpper hL hc
      calc (Q : ℝ) * intHt ((X (Sum.inl 2) - rename (originalIndex R) F : MvPolynomial (ValueVariables R) ℤ).coeff a)
          ≤ Q * Real.log (formMass F) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ J := hQ
    · have h0 : valueRelations F R (Sum.inl 1) = X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4) := rfl
      rw [h0]
      refine small _ ((totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X]; omega)))) ?_
      rw [hXm, hXm, hXm, monomial_mul_monomial, one_mul]
      refine diff _ _ ?_
      intro h'
      have := congrArg (fun f => f (Sum.inl 1)) h'
      simp at this
  · have h0 : valueRelations F R (Sum.inr e) = X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1)) :=
      rfl
    rw [h0]
    have he := e.isLt
    refine small _ ((totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
      ((totalDegree_mul _ _).trans ?_))) ?_
    · refine (add_le_add (totalDegree_pow _ _) (totalDegree_X _).le).trans ?_
      rw [totalDegree_X]
      omega
    · rw [X_pow_eq_monomial, hXm, hXm, monomial_mul_monomial, one_mul]
      refine diff _ _ ?_
      intro h'
      have := congrArg (fun f => f (Sum.inl 2)) h'
      simp at this
/-- 为所选多项式核对特征零下的数值条件。 原名 w439130.v447140.w215290。-/
theorem charZeroWitness {k Q R : ℕ} {J : ℝ} (hk : 1 ≤ k) (hJImpl : 0 ≤ J) (j : ℕ) (f : GeneratorIndex R) :
    CharZeroH k Q J (groupGenerators R j f) := by
  have key : ∀ P : MvPolynomial (ValueVariables R) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) →
      CharZeroH k Q J P := fun P hP hc => ⟨hP.trans hk, fun a => by
        rw [Liouville.smallLogHeight (hc a), mul_zero]
        exact hJImpl⟩
  have hX : ∀ i : ValueVariables R, CharZeroH k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X]
      split_ifs <;> simp
  have h1 : CharZeroH k Q J (1 : MvPolynomial (ValueVariables R) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> rcases f with f | e
  · obtain rfl | rfl : f = 0 ∨ f = 1 := by fin_cases f <;> simp
    · exact hX _
    · exact h1
  · exact hX _
  · obtain rfl | rfl : f = 0 ∨ f = 1 := by fin_cases f <;> simp
    · exact hX _
    · exact hX _
  · exact h1
end Arithmetic.Roth
end
end

/- P.M61493 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.PrimeLogCondition
   直接导入 P.M04309、P.M56035。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 将一元多项式齐次化后再乘两个坐标变量。 原名 w439130.v447140.w742595。-/
def augmentedHomogenization (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ := homogenizeBinary d f * X 0 * X 1
/-- 规定增广后的次数、无重性和系数范数。 原名 w439130.v447140.w659245。-/
def AugmentedFormProperties : Prop :=
  ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree = d → 2 ≤ d → Irreducible (f.map (Int.castRingHom ℚ)) →
    SquarefreeBinary (d + 2) (augmentedHomogenization d f) ∧ formMass (augmentedHomogenization d f) = coefficientNorm f
/-- 用素数集合外的因子与坐标绝对值给出局部范数乘积的下界。 原名 w439130.v447140.w508174。-/
def PadicProductLower : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ m x y : ℤ, m ≠ 0 → x ≠ 0 → y ≠ 0 →
    logAway S (m * x * y) ≤ Real.log |(m : ℝ)| + Real.log |(x : ℝ)| + Real.log |(y : ℝ)| +
        Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ∧
      1 / (|(x : ℝ)| * |(y : ℝ)|) ≤ ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)
end Arithmetic.Roth
end
end

/- P.M64656 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HSsubNatAbs
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
/-- 整除非零整数的素数具有正的分解重数。 原名 w439130.v447140.w536956。-/
theorem multiplicityPositive {M l : ℕ} (hl : l ∈ M.primeFactors) :
    1 ≤ M.factorization l :=
  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
/-- 逐素数判定素数幂乘积的支集。 原名 w439130.v447140.w922655。-/
theorem primeSupportOfProduct {S : Finset ℕ} {g : ℕ → ℕ} (hS : ∀ q ∈ S, q.Prime)
    (hg : ∀ q ∈ S, g q ≠ 0) (l : ℕ) : l ∈ (∏ q ∈ S, q ^ g q).primeFactors ↔ l ∈ S := by
  have hNeInProof : ∏ q ∈ S, q ^ g q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [Nat.mem_primeFactors_of_ne_zero hNeInProof]
  constructor
  · rintro ⟨hl, hdvd⟩
    obtain ⟨q, hq, hlq⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun q => q ^ g q)).mp hdvd
    have hLogIdentity_15 : l = q := (Nat.prime_dvd_prime_iff_eq hl (hS q hq)).mp (hl.dvd_of_dvd_pow hlq)
    exact hLogIdentity_15 ▸ hq
  · intro hl
    exact ⟨hS l hl, dvd_trans (dvd_pow_self l (hg l hl)) (Finset.dvd_prod_of_mem (fun q => q ^ g q) hl)⟩
/-- 将整数乘积的对数按素数幂展开。 原名 w439130.v447140.w013653。-/
theorem logPrimeFactorSum {s : Finset ℕ} (hs : ∀ l ∈ s, l ≠ 0) (g : ℕ → ℕ) :
    Real.log ((∏ l ∈ s, l ^ g l : ℕ) : ℝ) = ∑ l ∈ s, (g l : ℝ) * Real.log l := by
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro l hl
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (hs l hl))
/-- 对整数绝对值应用素数分解的对数公式。 原名 w439130.v447140.w048080。-/
theorem logAbsoluteFactorization (m : ℤ) :
    Real.log |(m : ℝ)| = ∑ l ∈ m.natAbs.primeFactors, (m.natAbs.factorization l : ℝ) * Real.log l := by
  have habs : |(m : ℝ)| = ((m.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
/-- 对赋值分组应用截断和对数求和估计。 原名 w439130.v447140.w517731。-/
theorem groupedTruncationLog : groupedLogBound := by
  intro stepsInProof n r a₀ y m hr hnr hn _hm
  have hSsubImpl : m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m) ⊆ m.natAbs.primeFactors :=
    Finset.filter_subset _ _
  have differentiableOnEqExp : ∀ l ∈ m.natAbs.primeFactors, 0 ≤ Real.log l := fun l hl =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le)
  have hT : (separatedValuePart a₀ y m).primeFactors = m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m) := by
    ext l
    unfold separatedValuePart
    exact primeSupportOfProduct (fun q hq => Nat.prime_of_mem_primeFactors (hSsubImpl hq))
      (fun q hq => Nat.one_le_iff_ne_zero.mp (multiplicityPositive (hSsubImpl hq))) l
  have oneOnePt : Real.log (separatedValuePart a₀ y m) = ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m),
      (m.natAbs.factorization l : ℝ) * Real.log l := by
    unfold separatedValuePart
    exact logPrimeFactorSum (fun q hq => (Nat.prime_of_mem_primeFactors (hSsubImpl hq)).ne_zero) _
  have hU : ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (bucketBase r e a₀ y m) =
      ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m),
        ((valuationBucket r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
          ((valuationStep r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
    have h1 : ∀ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (bucketBase r e a₀ y m) =
        ∑ l ∈ (m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m)).filter
            (fun l => valuationBucket r (m.natAbs.factorization l) = e),
          ((valuationBucket r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((valuationStep r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
      intro e _
      unfold bucketBase
      rw [hT, logPrimeFactorSum (fun q hq => (Nat.prime_of_mem_primeFactors
        (hSsubImpl (Finset.filter_subset _ _ hq))).ne_zero) (fun l => valuationStep r (m.natAbs.factorization l)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [(Finset.mem_filter.mp hl).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (stepsInProof n r _ hn hr hnr (multiplicityPositive (hSsubImpl hl))).1)) _
  have key : ∀ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m),
      (m.natAbs.factorization l : ℝ) * Real.log l -
          ((valuationBucket r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((valuationStep r (m.natAbs.factorization l) : ℝ) * Real.log l) ≤
        ((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
          n / r * ((m.natAbs.factorization l : ℝ) * Real.log l) := by
    intro l hl
    have h3 := (stepsInProof n r _ hn hr hnr (multiplicityPositive (hSsubImpl hl))).2.2
    rw [Nat.cast_mul, min_comm] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (differentiableOnEqExp l (hSsubImpl hl))
    calc _ = ((m.natAbs.factorization l : ℝ) - (valuationStep r (m.natAbs.factorization l) : ℝ) *
          ((valuationBucket r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ)) * Real.log l := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have h1 := Finset.sum_le_sum key
  have e1 : ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m),
      ((m.natAbs.factorization l : ℝ) * Real.log l -
          ((valuationBucket r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((valuationStep r (m.natAbs.factorization l) : ℝ) * Real.log l)) =
      ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m),
          (m.natAbs.factorization l : ℝ) * Real.log l -
        ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m),
          ((valuationBucket r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((valuationStep r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
    rw [Finset.sum_sub_distrib]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hSsubImpl (f := fun l =>
      ((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
        n / r * ((m.natAbs.factorization l : ℝ) * Real.log l))
    (fun l hl _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (differentiableOnEqExp l hl))
      (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (differentiableOnEqExp l hl))))
  have e3Impl : ∑ l ∈ m.natAbs.primeFactors, (((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
        n / r * ((m.natAbs.factorization l : ℝ) * Real.log l)) =
      truncatedLogVal (n - 1) m + n / r * Real.log |(m : ℝ)| := by
    unfold truncatedLogVal
    rw [Finset.sum_add_distrib, logAbsoluteFactorization, Finset.mul_sum]
  linarith [h1, e1, h2, e3Impl, oneOnePt, hU]
end Arithmetic.Roth
end

/- P.M69819 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.QMemSubmoduleDep
   直接导入 P.M04309。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 将整数权重的次数界归一化为实数滤过指标。 原名 w439130.v447140.w844290。-/
private theorem supportDegreeConversion {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] {n : ℕ} {Q : psIdl K (fun _ : ι => n)} {x : ℕ}
    (h : Q ∈ (dep4 p (fun _ : ι => n) K n Finset.univ).F x) :
    Q ∈ smDep p (fun _ : ι => n) K 1 ((x : ℝ) * p / (p : ℝ) ^ n) := by
  refine depIffSupp.2 fun a ha => ?_
  have h1 := (WVD.mvPIffSupp.1 h) a ha
  rw [WVD.finsupp2 (w := dep3 p n (Finset.univ : Finset ι))] at h1
  have h2 : (Finsupp.weight (dep3 p n (Finset.univ : Finset ι)) a : ℝ) ≤ x := by exact_mod_cast h1
  have h3 := finsuppEqPow (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have hi : valLtOne2 (Finset.univ : Finset ι) = 1 := by funext l; simp [valLtOne2]
  rw [hi] at h3
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [le_div_iff₀ hp, ← h3]
  exact mul_le_mul_of_nonneg_right h2 hp0
/-- 在一致的深度下比较子域的滤过子模。 原名 w439130.v447140.w008981。-/
private theorem uniformDepthSubmodule {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l : ι) (i : ℕ) :
    WVD.AnalyticAtH (dep4 p (fun _ : ι => n) K n Finset.univ) 1 i (aevalId p (fun _ : ι => n) K l) := by
  have h := depMem3 (p := p) (dep := fun _ : ι => n) (K := K) (n := n) Finset.univ l i
  simpa using h
/-- 控制第 i 层求值后所得多项式的权次。 原名 w439130.v447140.w868139。-/
theorem coordinateLayerEstimate {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l l' : ι) (e i : ℕ) :
    ((aevalId p (fun _ : ι => n) K l) ^ e * aevalId p (fun _ : ι => n) K l').coeff i ∈
      smDep p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hx := (((uniformDepthSubmodule (K := K) (p := p) n l i).pow e).mul (uniformDepthSubmodule (K := K) (p := p) n l' i)) i le_rfl
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert supportDegreeConversion hx using 2
  push_cast; ring
/-- 将坐标权次估计用于求值后的滤过层。 原名 w439130.v447140.w775795。-/
theorem coordinateLayerMembership {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [CommRing K] (n : ℕ) (l₀ l l' : ι) (e i : ℕ) :
    (aevalId p (fun _ : ι => n) K l₀ - (aevalId p (fun _ : ι => n) K l) ^ e * aevalId p (fun _ : ι => n) K l').coeff i ∈
      smDep p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hW := ((uniformDepthSubmodule (K := K) (p := p) n l i).pow e).mul (uniformDepthSubmodule (K := K) (p := p) n l' i)
  have h0 := (uniformDepthSubmodule (K := K) (p := p) n l₀ i).mono (WVD.monotoneMvP _)
    (show (1 : ℤ) ≤ (e : ℤ) * 1 + 1 by omega)
  have hx := (h0.add hW.exAlgClos) i le_rfl
  rw [← sub_eq_add_neg] at hx
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert supportDegreeConversion hx using 2
  push_cast; ring
/-- 合并多个滤过条件以证明目标多项式的隶属关系。 原名 w439130.v447140.w590635。-/
theorem filteredProductMembership {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {a : ProjH dep} {Q : psIdl K dep} {γ : ℝ}
    (h : monomial a 1 * Q ∈ smDep p dep K ω γ) : Q ∈ smDep p dep K ω γ := by
  refine depIffSupp.2 fun b hb => ?_
  have hab : a + b ∈ (monomial a 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hb
  have h1 := depIffSupp.1 h _ hab
  rw [mLeAdd (p := p)] at h1
  linarith [degNonneg (p := p) hω a]
end Arithmetic.Roth
end
end

/- P.M84126 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.SumEqCoeff
   直接导入 P.M04309、Q.M31110。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 将 Witt 分量逐项写成由 p 进制权重控制的单项式乘积。 原名 w439130.v447140.w356656。-/
theorem wittExpansionByDigits {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (n : ℕ) (x y : WittVector p S) (a : Fin n → ℕ) :
    ∏ j : Fin n, (x + y).coeff j ^ a j ∈ Submodule.span K
      {z | ∃ b c : Fin n → ℕ, ∑ i : Fin n, (b i + c i) * p ^ (i : ℕ) = ∑ j : Fin n, a j * p ^ (j : ℕ) ∧
        z = ∏ i : Fin n, x.coeff i ^ b i * y.coeff i ^ c i} := by
  classical
  set w : Fin 2 × Fin n → ℕ := fun v => p ^ (v.2 : ℕ) with hw
  set N : ℕ := ∑ j : Fin n, a j * p ^ (j : ℕ) with hN
  let gen : Fin 2 → WittVector p (MvPolynomial (Fin 2 × Fin n) ℤ) := fun t =>
    WittVector.mk p fun j => if h : j < n then X (t, ⟨j, h⟩) else 0
  have hgen : ∀ (u : Fin 2 × Fin n → ℤ) (s : ℤ), (∀ v, u v = s * (p : ℤ) ^ (v.2 : ℕ)) →
      ∀ (t : Fin 2) (m : ℕ), WVD.AnalyticAtH (WVD.mvP14 ℤ u) s m (gen t) := by
    intro u s hu t m j _
    simp only [gen, WittVector.coeff_mk]
    split_ifs with h
    · have := WVD.mvPMem2 (R := ℤ) u (t, ⟨j, h⟩)
      rwa [hu] at this
    · exact zero_mem _
  let Q : MvPolynomial (Fin 2 × Fin n) ℤ := ∏ j : Fin n, (gen 0 + gen 1).coeff j ^ a j
  have hQ : ∀ (u : Fin 2 × Fin n → ℤ) (s : ℤ), (∀ v, u v = s * (p : ℤ) ^ (v.2 : ℕ)) →
      Q ∈ (WVD.mvP14 ℤ u).F (s * N) := by
    intro u s hu
    have hj : ∀ j : Fin n, (gen 0 + gen 1).coeff j ∈ (WVD.mvP14 ℤ u).F (s * (p : ℤ) ^ (j : ℕ)) :=
      fun j => ((hgen u s hu 0 j).add (hgen u s hu 1 j)) j le_rfl
    have := WVD.MulSubgroups.inlMemInr (WVD.mvP14 ℤ u) (t := Finset.univ) fun j _ => WVD.MulSubgroups.pow _ (hj j) (a j)
    convert this using 2
    rw [hN]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hwt : ∀ m ∈ Q.support, Finsupp.weight w m = N := by
    intro m hm
    have h1 := hQ (fun v => (w v : ℤ)) 1 (fun v => by simp [hw])
    have h2 := hQ (fun v => -(w v : ℤ)) (-1) (fun v => by simp [hw])
    rw [one_mul] at h1
    rw [neg_one_mul] at h2
    exact le_antisymm (WVD.degreeFiltrationIff.1 h1 m hm) (WVD.negativeLevelIff.1 h2 m hm)
  let z : Fin 2 → WittVector p S := ![x, y]
  let g : Fin 2 × Fin n → S := fun v => (z v.1).coeff v.2
  let φ : MvPolynomial (Fin 2 × Fin n) ℤ →+* S := eval₂Hom (Int.castRingHom S) g
  have hmapImpl : ∀ t, WittVector.truncate n (WittVector.map φ (gen t)) = WittVector.truncate n (z t) := by
    intro t
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    simp [gen, φ, g, i.2]
  have hcoeff : ∀ j : Fin n, (x + y).coeff j = φ ((gen 0 + gen 1).coeff j) := by
    intro j
    have e : WittVector.truncate n (WittVector.map φ (gen 0 + gen 1)) = WittVector.truncate n (x + y) := by
      rw [map_add, map_add, hmapImpl 0, hmapImpl 1, map_add]
      rfl
    have h := congrArg (TruncatedWittVector.coeff j) e
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h.symm
  have hprodImpl : ∏ j : Fin n, (x + y).coeff j ^ a j = φ Q := by
    simp only [Q, map_prod, map_pow, hcoeff]
  rw [hprodImpl, Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [coe_eval₂Hom, eval₂_monomial, eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (Submodule.subset_span ?_) _
  rw [Set.mem_setOf_eq]
  refine ⟨fun i => m (0, i), fun i => m (1, i), ?_, ?_⟩
  · have e := hwt m hm
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
      Fin.sum_univ_two] at e
    simp only [smul_eq_mul, hw] at e
    rw [← e]
    simp only [add_mul, Finset.sum_add_distrib]
  · rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fin.prod_univ_two,
      ← Finset.prod_mul_distrib]
    rfl
end Arithmetic.Roth
end
end

/- P.M91422 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.AdmCondition
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
open MvPolynomial
/-- 全部素因子都已列入时，集合外的对数和为零。 原名 w439130.v447140.w081826。-/
theorem outsideLogZero {S : Finset ℕ} {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → l ∣ m.natAbs → l ∈ S) : logAway S m = 0 := by
  unfold logAway
  have hE : m.natAbs.primeFactors \ S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    exact h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
  rw [hE, Finset.sum_empty]
/-- 将集合外贡献为零的特例用于支集受限的二元型估计。 原名 w439130.v447140.w783359。-/
theorem transferSupportedForm : TransferToPolynomial := by
  intro adm C hC n d t hn hd κ hκ F hF S hS x y hxy hm hallImpl
  by_cases hlt : Real.log (pairHeight x y) < (C n d t : ℝ) * (1 + Real.log (formMass F))
  · exact Or.inl hlt
  · right
    have hB := hC n d t hn hd κ hκ F hF S hS x y hxy hm (not_lt.mp hlt)
    rw [outsideLogZero hallImpl, zero_add] at hB
    exact hB
end Arithmetic.Roth
end

/- P.M94886 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.MvPolynomial
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
open MvPolynomial
/-- 将两个变量与其和的乘积验证为无重三次齐次型。 原名 w439130.v447140.w126223。-/
theorem binaryCubicSquarefree : SquarefreeBinary 3 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) := by
  refine ⟨cubicAtOneTwo.1, ?_⟩
  simp only [map_mul, map_add, MvPolynomial.map_X]
  have nd : ∀ (p q : MvPolynomial (Fin 2) ℚ) (v : Fin 2 → ℚ), eval v p = 0 → eval v q = 1 → ¬ p ∣ q := by
    intro p q v hp hq h
    have h' := map_dvd (eval v) h
    rw [hp, hq, zero_dvd_iff] at h'
    exact one_ne_zero h'
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime.irreducible
  have hs : Irreducible (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) := by
    have hNeInProof : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h => by
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    refine irreducible_of_totalDegree_eq_one
      (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).totalDegree hNeInProof) fun x hx => ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact absurd (MvPolynomial.ext _ _ fun i => (zero_dvd_iff.mp (hx i)).trans (by simp)) hNeInProof
    · exact hx0.isUnit
  refine squarefree_mul_iff.mpr ⟨IsRelPrime.mul_left (h0.isRelPrime_iff_not_dvd.mpr ?_)
    (h1.isRelPrime_iff_not_dvd.mpr ?_), squarefree_mul_iff.mpr ⟨h0.isRelPrime_iff_not_dvd.mpr ?_,
    h0.squarefree, h1.squarefree⟩, hs.squarefree⟩
  · exact nd _ _ ![0, 1] (by simp) (by simp)
  · exact nd _ _ ![1, 0] (by simp) (by simp)
  · exact nd _ _ ![0, 1] (by simp) (by simp)
end Arithmetic.Roth
end

/- P.M04231 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.InlKey
   直接导入 P.M15286。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 在素数约化后验证辅助多项式判据。 原名 w439130.v447140.w796603。-/
theorem auxiliaryPrimeWitness : WittFactorization := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := splitOverWitt p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : wittBinary p n F = eval₂Hom (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n))))
      (aevalId p (commonDepth n) (ResGeo.PFC p)) (MvPolynomial.map (Int.castRingHom (WittVector p (ResGeo.PFC p))) F) := by
    rw [wittBinary, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hallImpl : wittBinary p n F = ∏ i, wittLinear p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [wittLinear]
  rw [hallImpl]
end Arithmetic.Roth
end
end

/- P.M32421 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.SubfieldMvPolynomial
   直接导入 P.M25128。-/
section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 把子域求值结论用于二元 Witt 坐标。 原名 w439130.v447140.w909654。-/
theorem binaryWittSpecialization : binaryWittMembership := by
  intro p _ n r F x y A
  rw [liftCarrierVariables, ev, ev]
  refine (MvPolynomial.aeval_rename _ _ _).trans ?_
  congr 2
  funext v
  simp only [Function.comp_apply, wittVec2]
  have h : encodedPoint r F x y (originalIndex (r ^ 2 + 1) v.1.1) = ![x, y] v.1.1 := by
    obtain ⟨⟨i, j⟩, hvAux⟩ := v
    fin_cases i <;> rfl
  exact congrArg (fun t : ℤ => (t : WittVector p (ResGeo.PFC p)).coeff v.1.2) h
end Arithmetic.Roth
end
