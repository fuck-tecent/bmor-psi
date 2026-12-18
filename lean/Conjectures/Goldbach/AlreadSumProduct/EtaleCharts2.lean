import Conjectures.Goldbach.AlreadSumProduct.DegreeOneCharPStep2
import Conjectures.Goldbach.AlreadSumProduct.EtaleCharts

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 通过雅可比矩阵构造平展坐标。通过泰勒展开逐次提升方程的解。 -/

/- P.M28795 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial Arithmetic.submoduleMatrix.NumberFieldSide
namespace ArithRelativeFormCond_6
/-- 给出 PowerSeries.coeff 1 (f * g) 的等价表达式。 -/ theorem powerSeriesEq_3 (f g : PowerSeries ℚ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
/-- 给出 PowerSeries.coeff 1 (f ^ n) 的等价表达式。 -/ theorem powerSeriesEq_10 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff 1 (f ^ n) = n * PowerSeries.constantCoeff f ^ (n - 1) * PowerSeries.coeff 1 f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, powerSeriesEq_3, ih, map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
/-- 给出 PowerSeries.constantCoeff (aeval z Q) 的等价表达式。 -/ theorem powerSeriesEqMvPoly_2 {σ : Type} (z : σ → PowerSeries ℚ) (Q : MvPolynomial σ ℤ) :
    PowerSeries.constantCoeff (aeval z Q) = aeval (fun l => PowerSeries.constantCoeff (z l)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]
/-- 给出 PowerSeries.coeff 1 (aeval z Q) 的等价表达式。 -/ theorem powerSeriesEqMvPoly_3 {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ) (Q : MvPolynomial σ ℤ) :
    PowerSeries.coeff 1 (aeval z Q) =
      ∑ l, aeval (fun l => PowerSeries.constantCoeff (z l)) (pderiv l Q) * PowerSeries.coeff 1 (z l) := by
  induction Q using MvPolynomial.induction_on with
  | C k =>
    have hk : (algebraMap ℤ (PowerSeries ℚ)) k = PowerSeries.C (k : ℚ) := by simp
    rw [aeval_C, hk, PowerSeries.coeff_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, powerSeriesEq_3, hp, powerSeriesEqMvPoly_2]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      apply_ite (aeval _), ite_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
/-- 给出 coeff 的计算公式。 -/ theorem powerSeriesEqSum {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ)
    (p : Polynomial (MvPolynomial σ ℤ)) (η : PowerSeries ℚ) :
    PowerSeries.coeff 1 (p.eval₂ (aeval z).toRingHom η) =
      p.sum (fun k e => PowerSeries.coeff 1 (aeval z e) * PowerSeries.constantCoeff η ^ k) +
        p.derivative.eval₂ (aeval fun l => PowerSeries.constantCoeff (z l)).toRingHom (PowerSeries.constantCoeff η) *
          PowerSeries.coeff 1 η := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _ (by simp)
      (by intros; simp [add_mul]), Polynomial.derivative_add, Polynomial.eval₂_add]
    ring
  | monomial n e =>
    rw [Polynomial.eval₂_monomial, Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial, powerSeriesEq_3, powerSeriesEq_10]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, map_pow, powerSeriesEqMvPoly_2]
    ring
/-- 选取 k 使 Q.coeff k ≠ 0。 -/ theorem coeffNePowerSeries (Q : Polynomial (PowerSeries ℚ)) (hQ : Q ≠ 0) (π : PowerSeries ℚ)
    (hπ : π ≠ 0) (hValueNeZero : PowerSeries.constantCoeff π = 0) (h : Q.eval π = 0) :
    ∃ k, Q.coeff k ≠ 0 ∧ PowerSeries.constantCoeff (Q.coeff k) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  refine ⟨k, ?_, ?_⟩
  · exact hk ▸ mt Polynomial.trailingCoeff_eq_zero.mp hQ
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : Q.coeff k = Q'.coeff 0 := by
    rw [hQ', Polynomial.coeff_X_pow_mul']
    simp
  have oneLeExpExp : Q'.eval π = 0 := by
    rw [hQ', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hπ)
  have hcc : PowerSeries.constantCoeff (Q'.eval π) = 0 := by rw [oneLeExpExp, map_zero]
  rw [← Polynomial.eval₂_hom, hValueNeZero, Polynomial.eval₂_at_zero] at hcc
  rw [hcoeff]
  exact hcc
variable {X b s r d : ℕ} {a : Fin d → ℚ}
/-- 化简左端为 k * PowerSeries.coeff n f。 -/ theorem powerSeriesEq_6 (n : ℕ) (k : ℤ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (algebraMap ℤ (PowerSeries ℚ) k * f) = k * PowerSeries.coeff n f := by
  rw [show algebraMap ℤ (PowerSeries ℚ) k = PowerSeries.C (k : ℚ) by simp, PowerSeries.coeff_C_mul]
/-- 由 mk 构造 evNIdl。 -/ def evNIdl (S : MvPIsLeft X b s r a) (e : Fin s → ℚ) (j : Fin s) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then S.imEqLm j else if n = 1 then e j else 0
/-- 化简左端为 S.imEqLm j。 -/ theorem powerSeriesEq_43 (S : MvPIsLeft X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.constantCoeff (evNIdl S e j) = S.imEqLm j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, evNIdl, PowerSeries.coeff_mk]
  simp
/-- 证明 PowerSeries.coeff 1 (evNIdl S e j) = e j。 -/ theorem powerSeriesEq_34 (S : MvPIsLeft X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.coeff 1 (evNIdl S e j) = e j := by
  simp [evNIdl, PowerSeries.coeff_mk]
/-- 用有限和定义 natDeg。 -/ def natDeg (S : MvPIsLeft X b s r a) (l : Fin d) : MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ j, C (S.right l (.inl j) * S.scale) * MvPolynomial.X (.inl j) + ∑ i, C (S.right l (.inr i)) * MvPolynomial.X (.inr i)
/-- 给出 coeff 的计算公式。 -/ theorem powerSeriesEqInl (S : MvPIsLeft X b s r a) (z : Fin s ⊕ Fin r → PowerSeries ℚ) (l : Fin d) (n : ℕ) :
    PowerSeries.coeff n (aeval z (natDeg S l)) =
      ∑ j, (S.right l (.inl j) * S.scale : ℚ) * PowerSeries.coeff n (z (.inl j)) +
        ∑ i, (S.right l (.inr i) : ℚ) * PowerSeries.coeff n (z (.inr i)) := by
  simp only [natDeg, map_add, map_sum, map_mul, aeval_X, aeval_C]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [← map_mul, powerSeriesEq_6]
    push_cast
    ring
  · rw [powerSeriesEq_6]
/-- 化简左端为 a l。 -/ theorem sumEq_109 (S : MvPIsLeft X b s r a) (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ k, (S.left m k : ℚ) * a k = a l := by
  have h := congrFun (congrFun S.inv.2.1 l)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ m, (S.right l m : ℚ) * ((S.left m k : ℚ) * a k) = (if l = k then 1 else 0) * a k := by
    intro k
    have hk := h k
    rw [Matrix.mul_apply, Matrix.one_apply] at hk
    have hq := congrArg (fun x : ℤ => (x : ℚ)) hk
    push_cast at hq
    rw [← hq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp [hk]
/-- 证明所列各项总次数条件。 -/ theorem totalDegreeLeSupportCoeff_4 (S : MvPIsLeft X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) (l : Fin d) :
    (natDeg S l).totalDegree ≤ 1 ∧ supportCoeff (natDeg S l) ≤ X ^ (3 * b) := by
  have hX1 : 1 ≤ X := by omega
  have cardAux_132 : d ≤ X ^ b := hdb.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))
  have htermA : ∀ (k : ℤ) (v : Fin s ⊕ Fin r), (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ).totalDegree ≤ 1 ∧
      supportCoeff (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ) = k.natAbs := by
    intro k v
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [totalDegree_C, totalDegree_X]
    · rw [C_mul_X_eq_monomial, SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => (htermA _ _).1)
  · have hpos : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    unfold natDeg
    refine (SupportTsubTsubApplyTheory.supportCoeffBound_3 _ _).trans ((add_le_add (SupportTsubTsubApplyTheory.supportCoeffBound _ _)
      (SupportTsubTsubApplyTheory.supportCoeffBound _ _)).trans ?_)
    refine (add_le_add (Finset.sum_le_sum fun j _ => (?_ : _ ≤ X ^ b * X ^ b))
      (Finset.sum_le_sum fun i _ => (?_ : _ ≤ X ^ b * X ^ b))).trans ?_
    · rw [(htermA _ _).2, Int.natAbs_mul]
      exact Nat.mul_le_mul (S.inv.2.2.2 l _) S.hScaleDistinct.2
    · rw [(htermA _ _).2]
      exact (S.inv.2.2.2 l _).trans (Nat.le_mul_of_pos_right _ hpos)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc s * (X ^ b * X ^ b) + r * (X ^ b * X ^ b) = d * (X ^ b * X ^ b) := by rw [← hsr, add_mul]
        _ ≤ X ^ b * (X ^ b * X ^ b) := Nat.mul_le_mul_right _ cardAux_132
        _ = X ^ (3 * b) := by ring
/-- 用有限和定义 lift。 -/ def lift (S : MvPIsLeft X b s r a) (c : ℕ) (ξ : MvPolynomial (Fin d) ℤ) : MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ ξ.support, C (ξ.coeff m * S.scale ^ (c - m.sum fun _ e => e)) * ∏ l ∈ m.support, natDeg S l ^ m l
/-- 给出 aeval z (lift S c ξ) 的等价表达式。 -/ theorem aevalEqEval_17 (S : MvPIsLeft X b s r a) {c : ℕ} {ξ : MvPolynomial (Fin d) ℤ} (hξ : ξ.totalDegree ≤ c)
    (z : Fin s ⊕ Fin r → PowerSeries ℚ) (γ : Fin d → PowerSeries ℚ)
    (hγ : ∀ l, aeval z (natDeg S l) = S.scale * γ l) :
    aeval z (lift S c ξ) = (S.scale : PowerSeries ℚ) ^ c * aeval γ ξ := by
  rw [lift, aeval_def γ, eval₂_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegAux : (m.sum fun _ e => e) ≤ c := (le_totalDegree hm).trans hξ
  have hpowA : (S.scale : PowerSeries ℚ) ^ (c - m.sum fun _ e => e) *
      (S.scale : PowerSeries ℚ) ^ (∑ l ∈ m.support, m l) = (S.scale : PowerSeries ℚ) ^ c := by
    rw [← pow_add]
    exact congrArg _ (Nat.sub_add_cancel hdegAux)
  simp only [map_mul, map_prod, map_pow, map_intCast, hγ, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [← hpowA]
  ring
/-- 证明多项式的次数及系数界。 -/ theorem isRatGt (S : MvPIsLeft X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) {c : ℕ}
    {ξ : MvPolynomial (Fin d) ℤ} (hξ : MatDer 2 c ξ) : MatDer X (c + 4 * b * c + b) (lift S c ξ) := by
  have hX1 : 1 ≤ X := by omega
  have hdegAux : ∀ m ∈ ξ.support, ∑ l ∈ m.support, m l ≤ c := fun m hm => (le_totalDegree hm).trans hξ.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
    refine (Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (totalDegreeLeSupportCoeff_4 S hX hsr hdb l).1)).trans ?_
    simpa using hdegAux m hm
  · calc supportCoeff (lift S c ξ)
        ≤ ∑ m ∈ ξ.support, (ξ.coeff m).natAbs * (X ^ (b * c) * X ^ (3 * b * c)) := by
          refine (SupportTsubTsubApplyTheory.supportCoeffBound _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (SupportTsubTsubApplyTheory.supportCoeffBound_2 _ _).trans ?_
          rw [C_apply, SupportTsubTsubApplyTheory.supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
          · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (X ^ b) ^ c :=
                  (Nat.pow_le_pow_left S.hScaleDistinct.2 _).trans
                    (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (Nat.sub_le _ _))
              _ = X ^ (b * c) := (pow_mul _ _ _).symm
          · refine (SupportTsubTsubApplyTheory.supportCoeffBound_5 _ _).trans ?_
            calc ∏ l ∈ m.support, supportCoeff (natDeg S l ^ m l) ≤ ∏ l ∈ m.support, X ^ (3 * b * m l) :=
                  Finset.prod_le_prod fun l _ => (SupportTsubTsubApplyTheory.supportCoeffBound_7 _ _).trans
                    ((Nat.pow_le_pow_left (totalDegreeLeSupportCoeff_4 S hX hsr hdb l).2 _).trans (pow_mul _ _ _).symm.le)
              _ = X ^ (3 * b * ∑ l ∈ m.support, m l) := by
                  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
              _ ≤ X ^ (3 * b * c) := Nat.pow_le_pow_right hX1 (Nat.mul_le_mul_left _ (hdegAux m hm))
      _ = supportCoeff ξ * (X ^ (b * c) * X ^ (3 * b * c)) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ c * (X ^ (b * c) * X ^ (3 * b * c)) :=
          Nat.mul_le_mul_right _ (hξ.2.trans (Nat.pow_le_pow_left hX c))
      _ ≤ X ^ (c + 4 * b * c + b) := by
          rw [← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right hX1 (by nlinarith)
/-- 证明多项式的次数及系数界。 -/ theorem sizeAux_2 {σ : Type} {Y b b' : ℕ} (hY : 1 ≤ Y) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : MatDer Y b P) :
    MatDer Y b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hY h)⟩
/-- 证明 PowerSeries.coeff 1 η = ∑ j, e j * w j i。 -/ theorem powerSeriesEqSum_2 (S : MvPIsLeft X b s r a) (w : Fin s → Fin r → ℚ) (hslAux : LocLocalTensorTensorData S w) (e : Fin s → ℚ)
    (i : Fin r) {η : PowerSeries ℚ} (hη : (S.eqn i).eval₂ (aeval (evNIdl S e)).toRingHom η = 0)
    (hPowerSeriesEq_3 : PowerSeries.constantCoeff η = mvPolyIteratedPreimage S i) :
    PowerSeries.coeff 1 η = ∑ j, e j * w j i := by
  have h1 := congrArg (PowerSeries.coeff 1) hη
  rw [powerSeriesEqSum, map_zero, hPowerSeriesEq_3] at h1
  simp only [powerSeriesEq_43, powerSeriesEqMvPoly_3, powerSeriesEq_34] at h1
  obtain ⟨hD, hw⟩ := hslAux i
  set D := (S.eqn i).derivative.eval₂ (aeval S.imEqLm).toRingHom (mvPolyIteratedPreimage S i) with den12
  have hsum : (S.eqn i).sum (fun k P => (∑ j, aeval S.imEqLm (pderiv j P) * e j) * mvPolyIteratedPreimage S i ^ k) =
      -(D * ∑ j, e j * w j i) := by
    have hswap : (S.eqn i).sum (fun k P => (∑ j, aeval S.imEqLm (pderiv j P) * e j) * mvPolyIteratedPreimage S i ^ k) =
        ∑ j, e j * (S.eqn i).sum (fun k P => aeval S.imEqLm (pderiv j P) * mvPolyIteratedPreimage S i ^ k) := by
      simp only [Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination e j * hw j
  rw [hsum] at h1
  have hzeroA : D * (PowerSeries.coeff 1 η - ∑ j, e j * w j i) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzeroA).resolve_left hD)
end ArithRelativeFormCond_6
open ArithRelativeFormCond_6 in
/-- 证明条件 ArithRelativeFormCond_6。 -/ theorem inlInr_28 : ArithRelativeFormCond_6 := by
  intro oneLeExpExp hvalAux X b c s r d N a S w ξ hX hsr hdb hslAux hξ
  by_cases hrel : MvPolyAevalCond_2 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.imEqLm
  · exact Or.inl hrel
  refine Or.inr fun e => ?_
  have hX1 : 1 ≤ X := by omega
  have hlift : ∀ i, ∃ η : PowerSeries ℚ, (S.eqn i).eval₂ (aeval (evNIdl S e)).toRingHom η = 0 ∧
      PowerSeries.constantCoeff η = mvPolyIteratedPreimage S i := by
    intro i
    have hmapAux : ((S.eqn i).map (aeval (evNIdl S e)).toRingHom).map PowerSeries.constantCoeff =
        (S.eqn i).map (aeval S.imEqLm).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact MvPolynomial.ringHom_ext (fun k => by simp) (fun j => by simp [powerSeriesEq_43])
    obtain ⟨η, h0, hc⟩ := oneLeExpExp ℚ ((S.eqn i).map (aeval (evNIdl S e)).toRingHom) (mvPolyIteratedPreimage S i)
      (by rw [hmapAux, Polynomial.eval_map]; exact (S.eqnMonic i).2.2)
      (by rw [hmapAux, Polynomial.derivative_map, Polynomial.eval_map]; exact (hslAux i).1)
    exact ⟨η, by rwa [Polynomial.eval_map] at h0, hc⟩
  choose η hη hPowerSeriesEq_3 using hlift
  have hOneBd22 : ∀ i, PowerSeries.coeff 1 (η i) = ∑ j, e j * w j i := fun i => powerSeriesEqSum_2 S w hslAux e i (hη i) (hPowerSeriesEq_3 i)
  set z : Fin s ⊕ Fin r → PowerSeries ℚ := Sum.elim (evNIdl S e) η with hz
  set γ : Fin d → PowerSeries ℚ := fun l => PowerSeries.C ((S.scale : ℚ)⁻¹) * aeval z (natDeg S l) with hγ
  have evalEqNatDegree : (S.scale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr S.hScaleDistinct.1
  have hScaleEqPowerSeries : (S.scale : PowerSeries ℚ) = PowerSeries.C (S.scale : ℚ) := by simp
  have hform : ∀ l, aeval z (natDeg S l) = (S.scale : PowerSeries ℚ) * γ l := by
    intro l
    simp only [hγ, ← mul_assoc]
    rw [hScaleEqPowerSeries, ← map_mul, mul_inv_cancel₀ evalEqNatDegree, map_one, one_mul]
  have hcoeff : ∀ n l, PowerSeries.coeff n (γ l) = (S.scale : ℚ)⁻¹ * PowerSeries.coeff n (aeval z (natDeg S l)) :=
    fun n l => PowerSeries.coeff_C_mul _ _ _
  have hValueNonneg_24 : ∀ l, PowerSeries.coeff 0 (γ l) = a l := by
    intro l
    rw [hcoeff, powerSeriesEqInl]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesEq_43,
      hPowerSeriesEq_3, mvPolyIteratedPreimage, MvPIsLeft.imEqLm]
    rw [← sumEq_109 S l, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> field_simp
  have hSubMemIdeal_2 : ∀ l, PowerSeries.coeff 1 (γ l) = ∑ j, e j * Matrix.of (inlInr_33 S w) j l := by
    intro l
    rw [hcoeff, powerSeriesEqInl]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, powerSeriesEq_34, hOneBd22, Matrix.of_apply, inlInr_33]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by field_simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  refine ⟨γ, fun l => ⟨hValueNonneg_24 l, hSubMemIdeal_2 l⟩, fun j hj => ?_⟩
  by_contra hNeA
  have hG : ∀ i, (S.eqn i).Monic ∧ NatDegreeCoeffCond X (c + 4 * b * c + b) (S.eqn i) := fun i =>
    ⟨(S.eqnMonic i).1, (S.eqnMonic i).2.1.1.trans (by omega),
      fun k => sizeAux_2 hX1 (by omega) ((S.eqnMonic i).2.1.2 k)⟩
  obtain ⟨R, isLtAux_6, hRs, hR⟩ := hvalAux X (c + 4 * b * c + b) s r S.eqn (lift S c (ξ j)) hX hG
    (isRatGt S hX hsr hdb (hξ j))
  have hπ : aeval z (lift S c (ξ j)) = (S.scale : PowerSeries ℚ) ^ c * aeval γ (ξ j) :=
    aevalEqEval_17 S (hξ j).1 z γ hform
  have hScaleDistinct_2 : (S.scale : PowerSeries ℚ) ≠ 0 := by
    rw [hScaleEqPowerSeries]
    exact fun h => evalEqNatDegree (by simpa using congrArg PowerSeries.constantCoeff h)
  have hValDistinct_4 : aeval z (lift S c (ξ j)) ≠ 0 := by
    rw [hπ]
    exact mul_ne_zero (pow_ne_zero _ hScaleDistinct_2) hNeA
  have hValueNeZero : PowerSeries.constantCoeff (aeval z (lift S c (ξ j))) = 0 := by
    have ha : (fun l => PowerSeries.constantCoeff (γ l)) = a :=
      funext fun l => by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hValueNonneg_24]
    rw [hπ, map_mul, powerSeriesEqMvPoly_2, ha, hj, mul_zero]
  obtain ⟨k, hk, hk0Aux⟩ := coeffNePowerSeries (R.map (aeval (evNIdl S e)).toRingHom)
    (isLtAux_6.map _).ne_zero _ hValDistinct_4 hValueNeZero (by
      rw [Polynomial.eval_map]
      convert hR (PowerSeries ℚ) (evNIdl S e) η (by convert hη; exact Subsingleton.elim _ _) <;>
        exact Subsingleton.elim _ _)
  rw [Polynomial.coeff_map] at hk hk0Aux
  refine hrel ⟨R.coeff k, fun h0 => hk (by rw [h0, map_zero]), sizeAux_2 hX1 ?_ (hRs.2 k), ?_⟩
  · have hrd : r + 1 ≤ d + 1 := by omega
    have hbase : c + 4 * b * c + b + 2 ≤ 4 * (c + 1) * (b + 1) := by nlinarith
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by norm_num) hrd))
  · have hcc := powerSeriesEqMvPoly_2 (evNIdl S e) (R.coeff k)
    simp only [powerSeriesEq_43] at hcc
    rw [← hcc]
    exact hk0Aux
end Arithmetic.One
end
end

/- P.M79339 -/
section
noncomputable section
namespace Arithmetic.One
namespace EqnDerivativeCond
open Polynomial
section PairAnalyticOnNhdCond
variable {A : Type*} [CommRing A]
/-- 给出 (p.comp (C a * X)).coeff k 的等价表达式。 -/ theorem coeffEq_29 (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k = p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]
/-- 用有限和定义 tendstoNe。 -/ def tendstoNe (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))
/-- 证明关于系数的条件。 -/ theorem tendstoDistinctEqCoeff (p : A[X]) (m c c' k : ℕ) : (tendstoNe p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A)) else 0 := by
  simp only [tendstoNe, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]
/-- 证明 (tendstoNe p m c c').natDegree ≤ m。 -/ theorem tendstoDistinctLeM (p : A[X]) (m c c' : ℕ) : (tendstoNe p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [tendstoDistinctEqCoeff, ite_eq_right (by omega)]
/-- 证明首项系数为一。 -/ theorem tendstoDistinctMonic (p : A[X]) (m c c' : ℕ) : (tendstoNe p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (tendstoDistinctLeM p m c c') (by simp [tendstoDistinctEqCoeff])
/-- 由外延性得含积的等式。 -/ theorem tendstoDistinctEqPow (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c) (hp : p.natDegree ≤ m) :
    (tendstoNe p m c c').comp (C ((c * c' : ℕ) : A) * X) = C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [coeffEq_29, tendstoDistinctEqCoeff, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k = j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp
end PairAnalyticOnNhdCond
section Order
variable {K : Type*} [Field K]
/-- 取值为 (taylor z g).natTrailingDegree。 -/ def taylorNatTrailingDegree (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree
/-- 反证得 1 ≤ taylorNatTrailingDegree g z。 -/ theorem oneBound_149 {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤ taylorNatTrailingDegree g z := by
  by_contra h
  have h0 : taylorNatTrailingDegree g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← taylorNatTrailingDegree, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))
/-- 证明 taylorNatTrailingDegree g z ≤ g.natDegree。 -/ theorem natDegreeBound_15 (g : K[X]) (z : K) : taylorNatTrailingDegree g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le
/-- 化简左端为 0。 -/ theorem hasseDerivEqZero_2 (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (taylorNatTrailingDegree g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree (by have := oneBound_149 hg hz; unfold taylorNatTrailingDegree at this ⊢; omega)
/-- 证明左端非零。 -/ theorem derivativeNeZero_8 [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (derivative (hasseDeriv (taylorNatTrailingDegree g z - 1) g)).eval z ≠ 0 := by
  have h1 := oneBound_149 hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (taylorNatTrailingDegree g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (taylorNatTrailingDegree g z - 1) = taylorNatTrailingDegree g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 := fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this
end Order
section PairComm
open Arithmetic.submoduleMatrix.NumberFieldSide
variable {σ : Type}
/-- 估计 supportCoeff (MvPolynomial.C n * P) 的上界。 -/ theorem supportCoeffLeNatAbs_6 (n : ℤ) (P : MvPolynomial σ ℤ) : supportCoeff (MvPolynomial.C n * P) ≤ n.natAbs * supportCoeff P := by
  unfold supportCoeff
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_645 {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : MatDer X b P) (hb : b ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : MatDer X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (supportCoeffLeNatAbs_6 n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_423 {X B : ℕ} (hX : 1 ≤ X) : MatDer X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [supportCoeff] using Nat.one_le_pow _ _ hX⟩
/-- 证明多项式的次数及系数界。 -/ theorem matrixGt_11 {X B : ℕ} : MatDer X B (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp [supportCoeff]⟩
end PairComm
section State
open Arithmetic.submoduleMatrix.NumberFieldSide
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a)
/-- 用多项式取值定义 eqnMvPoly。 -/ def eqnMvPoly (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.imEqLm).toRingHom
/-- 由 taylorNatTrailingDegree 构造 order。 -/ def order (i : Fin r) : ℕ := taylorNatTrailingDegree (eqnMvPoly S i) (mvPolyIteratedPreimage S i)
/-- 取值为 hasseDeriv (order S i - 1) (S.eqn i)。 -/ def polynomialMvPoly_54 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) := hasseDeriv (order S i - 1) (S.eqn i)
/-- 取值为 (S.eqn i).natDegree - (order S i - 1)。 -/ def eqnNatDegree_3 (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)
/-- 取值为 (S.eqn i).natDegree.choose (order S i - 1)。 -/ def eqnNatDegree_2 (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)
/-- 用有限积定义 univErase_8。 -/ def univErase_8 (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, eqnNatDegree_2 S j
/-- 取值为 ∏ j, eqnNatDegree_2 S j。 -/ def orderAux_26 : ℕ := ∏ j, eqnNatDegree_2 S j
/-- 用次数定义 polynomialMvPoly_56。 -/ def polynomialMvPoly_56 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  tendstoNe (polynomialMvPoly_54 S i) (eqnNatDegree_3 S i) (eqnNatDegree_2 S i) (univErase_8 S i)
variable (i : Fin r)
/-- 证明 eqnMvPoly S i 非零。 -/ theorem valueNeZero_211 : eqnMvPoly S i ≠ 0 :=
  ((S.eqnMonic i).1.map _).ne_zero
/-- 化简左端为 0。 -/ theorem evalEqZero_76 : (eqnMvPoly S i).eval (mvPolyIteratedPreimage S i) = 0 := by
  rw [eqnMvPoly, eval_map]; exact (S.eqnMonic i).2.2
/-- 证明 1 ≤ order S i。 -/ theorem oneLeHahnSeries : 1 ≤ order S i := oneBound_149 (valueNeZero_211 S i) (evalEqZero_76 S i)
/-- 证明 order S i ≤ (S.eqn i).natDegree。 -/ theorem orderLeEqn : order S i ≤ (S.eqn i).natDegree :=
  (natDegreeBound_15 _ _).trans ((S.eqnMonic i).1.natDegree_map _).le
/-- 证明 1 ≤ eqnNatDegree_3 S i。 -/ theorem oneBound_165 : 1 ≤ eqnNatDegree_3 S i := by
  have := oneLeHahnSeries S i; have := orderLeEqn S i; unfold eqnNatDegree_3; omega
/-- 给出 (polynomialMvPoly_54 S i).coeff k 的等价表达式。 -/ theorem coeffEqOrder (k : ℕ) : (polynomialMvPoly_54 S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k
/-- 证明含次数的等式。 -/ theorem coeffEqMvPoly_6 :
    (polynomialMvPoly_54 S i).coeff (eqnNatDegree_3 S i) = (eqnNatDegree_2 S i : MvPolynomial (Fin s) ℤ) := by
  have := oneLeHahnSeries S i; have := orderLeEqn S i
  rw [coeffEqOrder, eqnNatDegree_3, show (S.eqn i).natDegree - (order S i - 1) + (order S i - 1) =
    (S.eqn i).natDegree by omega, (S.eqnMonic i).1.coeff_natDegree, mul_one, eqnNatDegree_2]
/-- 估计 (polynomialMvPoly_54 S i).natDegree 的上界。 -/ theorem natDegreeBound_16 : (polynomialMvPoly_54 S i).natDegree ≤ eqnNatDegree_3 S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := oneLeHahnSeries S i
    rw [coeffEqOrder, coeff_eq_zero_of_natDegree_lt (by unfold eqnNatDegree_3 at hk; omega), mul_zero]
/-- 化简左端为 0。 -/ theorem evalEqZero_90 :
    (polynomialMvPoly_54 S i).eval₂ (MvPolynomial.aeval S.imEqLm).toRingHom (mvPolyIteratedPreimage S i) = 0 := by
  rw [← eval_map, polynomialMvPoly_54, ← hasseDeriv_map]
  exact hasseDerivEqZero_2 _ _ (valueNeZero_211 S i) (evalEqZero_76 S i)
/-- 证明左端非零。 -/ theorem derivativeNeZero_6 :
    (derivative (polynomialMvPoly_54 S i)).eval₂ (MvPolynomial.aeval S.imEqLm).toRingHom (mvPolyIteratedPreimage S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, polynomialMvPoly_54, ← hasseDeriv_map]
  exact derivativeNeZero_8 _ _ (valueNeZero_211 S i) (evalEqZero_76 S i)
/-- 证明 eqnNatDegree_2 S i 为正。 -/ theorem valuePos_120 : 0 < eqnNatDegree_2 S i := Nat.choose_pos (by have := orderLeEqn S i; omega)
/-- 给出 orderAux_26 S 的等价表达式。 -/ theorem univEraseEq : orderAux_26 S = eqnNatDegree_2 S i * univErase_8 S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
/-- 证明 univErase_8 S i 为正。 -/ theorem univErasePos : 0 < univErase_8 S i := Finset.prod_pos fun j _ => valuePos_120 S j
end State
section Root
open Arithmetic.submoduleMatrix.NumberFieldSide
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) (i : Fin r)
/-- 证明 orderAux_26 S 为正。 -/ theorem valuePos_164 : 0 < orderAux_26 S := Finset.prod_pos fun j _ => valuePos_120 S j
/-- 证明所列各项多项式取值条件。 -/ theorem evalEqDerivative_5 :
    (polynomialMvPoly_56 S i).eval₂ (MvPolynomial.aeval S.imEqLm).toRingHom ((orderAux_26 S : ℚ) * mvPolyIteratedPreimage S i) = 0 ∧
    (derivative (polynomialMvPoly_56 S i)).eval₂ (MvPolynomial.aeval S.imEqLm).toRingHom
      ((orderAux_26 S : ℚ) * mvPolyIteratedPreimage S i) ≠ 0 := by
  have hc := tendstoDistinctEqPow (polynomialMvPoly_54 S i) (c' := univErase_8 S i) (oneBound_165 S i)
    (coeffEqMvPoly_6 S i) (natDegreeBound_16 S i)
  have hK : ((eqnNatDegree_2 S i * univErase_8 S i : ℕ) : ℚ) = orderAux_26 S := by rw [univEraseEq S i]
  have hN : ((eqnNatDegree_2 S i ^ (eqnNatDegree_3 S i - 1) * univErase_8 S i ^ eqnNatDegree_3 S i : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (valuePos_120 S i).ne') (pow_ne_zero _ (univErasePos S i).ne'))
  unfold polynomialMvPoly_56
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.imEqLm).toRingHom (mvPolyIteratedPreimage S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, evalEqZero_90, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.imEqLm).toRingHom (mvPolyIteratedPreimage S i) (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (derivativeNeZero_6 S i) h.symm
end Root
section Bounds
open Arithmetic.submoduleMatrix.NumberFieldSide
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) (i : Fin r)
/-- 以 X ^ ((b + 2) ^ 3) 作为左端的上界。 -/ theorem powBoundAux_806 {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)
/-- 证明 eqnNatDegree_2 S i ≤ X ^ b。 -/ theorem powBoundAux_759 (hX : 2 ≤ X) : eqnNatDegree_2 S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.eqnMonic i).2.1.1).trans (Nat.pow_le_pow_left hX b))
/-- 估计 ∏ j ∈ t, eqnNatDegree_2 S j 的上界。 -/ theorem prodLePow_6 (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, eqnNatDegree_2 S j ≤ (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => powBoundAux_759 S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _) ((Finset.card_le_univ t).trans (by simpa using hr)))
/-- 证明多项式的次数及系数界。 -/ theorem coeffAux_28 (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    MatDer X ((b + 2) ^ 3) ((polynomialMvPoly_56 S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have hdegAux := (S.eqnMonic i).2.1.1
  have ho := oneLeHahnSeries S i
  have ho' := orderLeEqn S i
  rw [polynomialMvPoly_56, tendstoDistinctEqCoeff]
  split_ifs with h1 h2
  · exact mvPolyAux_423 hX1
  · have hk : k < eqnNatDegree_3 S i := lt_of_le_of_ne h1 h2
    unfold eqnNatDegree_3 at hk h1
    set e := eqnNatDegree_2 S i ^ (eqnNatDegree_3 S i - 1 - k) * univErase_8 S i ^ (eqnNatDegree_3 S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (polynomialMvPoly_54 S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [coeffEqOrder]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine mvPolyAux_645 _ _ ((S.eqnMonic i).2.1.2 _) ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (powBoundAux_806 hX1)
    have eqnsAux_3 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have hdd : eqnNatDegree_3 S i ≤ b := (Nat.sub_le _ _).trans hdegAux
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (powBoundAux_759 S i hX) _).trans (Nat.pow_le_pow_right eqnsAux_3 (by omega))
    · exact (Nat.pow_le_pow_left (prodLePow_6 S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ eqnsAux_3) (by omega))
  · exact matrixGt_11
end Bounds
end EqnDerivativeCond
open EqnDerivativeCond Arithmetic.submoduleMatrix.NumberFieldSide in
/-- 证明条件 EqnDerivativeCond。 -/ theorem leAddRightLeSelfPow : EqnDerivativeCond := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have eqnsAux_3 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have hvAux : ∀ i, (((S.scale * (orderAux_26 S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (orderAux_26 S : ℚ) * mvPolyIteratedPreimage S i := fun i => by
    simp only [mvPolyIteratedPreimage]; push_cast; ring
  let S' : MvPIsLeft X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j => (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * orderAux_26 S
      hScaleDistinct := ⟨mul_ne_zero S.hScaleDistinct.1 (Nat.cast_ne_zero.2 (valuePos_164 S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.hScaleDistinct.2 (prodLePow_6 S hX hr _)).trans (le_trans ?_ (powBoundAux_806 hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ eqnsAux_3))))
              eqnsAux_3⟩
      eqn := polynomialMvPoly_56 S
      eqnMonic := fun i => ⟨tendstoDistinctMonic _ _ _ _,
        ⟨(tendstoDistinctLeM _ _ _ _).trans ((Nat.sub_le _ _).trans ((S.eqnMonic i).2.1.1.trans hB)),
          coeffAux_28 S i hX hr⟩, by rw [hvAux]; exact (evalEqDerivative_5 S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (evalEqDerivative_5 S i).2
  rwa [← hvAux] at this
end Arithmetic.One
end
end

/- P.M60909 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.submoduleMatrix.NumberFieldSide
namespace NumFieldMvPolyCond_43
/-- 估计 ‖(Finset.univ.val.map f).esymm j‖ 的上界。 -/ private theorem univLeCard_2 {ι : Type} [Fintype ι] (f : ι → ℂ) (j : ℕ) :
    ‖(Finset.univ.val.map f).esymm j‖ ≤ 2 ^ Fintype.card ι * ∏ i, max 1 ‖f i‖ := by
  classical
  rw [Finset.esymm_map_val]
  have hA : 0 ≤ ∏ i, max 1 ‖f i‖ := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have h1 : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset ι), ‖t.prod f‖ ≤ ∏ i, max 1 ‖f i‖ := by
    intro t _
    rw [norm_prod, ← Finset.prod_sdiff (Finset.subset_univ t)]
    have h2 : ∏ i ∈ t, ‖f i‖ ≤ ∏ i ∈ t, max 1 ‖f i‖ := by
      gcongr with i hi
      exact le_max_right _ _
    have h3 : (1 : ℝ) ≤ ∏ i ∈ Finset.univ \ t, max 1 ‖f i‖ := by
      calc (1 : ℝ) = ∏ i ∈ Finset.univ \ t, (1 : ℝ) := by simp
        _ ≤ ∏ i ∈ Finset.univ \ t, max 1 ‖f i‖ := by
          gcongr with i hi
          exact le_max_left _ _
    exact h2.trans (le_mul_of_one_le_left
      (Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)) h3)
  calc ‖∑ t ∈ Finset.powersetCard j Finset.univ, t.prod f‖
      ≤ ∑ t ∈ Finset.powersetCard j Finset.univ, ‖t.prod f‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset ι), ∏ i, max 1 ‖f i‖ := Finset.sum_le_sum h1
    _ = (Finset.powersetCard j (Finset.univ : Finset ι)).card * ∏ i, max 1 ‖f i‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * ∏ i, max 1 ‖f i‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hA
          rw [Finset.card_powersetCard, Finset.card_univ]
          exact_mod_cast Nat.choose_le_two_pow _ _
/-- 选取 D 使 0 < D。 -/ private theorem isIntegralEqFinitePlace {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : F) * x) ∧ (D : ℝ) = ∏ᶠ v : FinitePlace F, max (v x) 1 := by
  classical
  obtain ⟨y, hy0, hyi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  set m₀ : ℕ := y.natAbs * y.natAbs with hm₀
  have hm0 : 0 < m₀ := Nat.mul_pos (Int.natAbs_pos.mpr hy0) (Int.natAbs_pos.mpr hy0)
  have hcast : (m₀ : F) = (y : F) * y := by
    rw [hm₀, ← Int.cast_natCast, Int.natAbs_mul_self, Int.cast_mul]
  have hmxImpl : IsIntegral ℤ ((m₀ : F) * x) := by
    rw [hcast, mul_assoc]
    refine IsIntegral.mul ?_ (by rwa [zsmul_eq_mul] at hyi)
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F y))
  set a : 𝓞 F := ⟨(m₀ : F) * x, hmxImpl⟩ with mvPowerSeriesSlice
  set v : Fin 2 → 𝓞 F := ![(m₀ : 𝓞 F), a] with gramSchmidtNormedAux_2
  have hvAux : v ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp only [gramSchmidtNormedAux_2, Matrix.cons_val_zero, Pi.zero_apply, Nat.cast_eq_zero] at h0
    exact hm0.ne' h0
  set J : Ideal (𝓞 F) := Ideal.span (Set.range v) with idealSpan_50
  have hJA := absNorm_mul_finprod_finitePlace_eq_one hvAux
  have hIsEqIdeal : (m₀ : 𝓞 F) ∈ J := Ideal.subset_span ⟨0, rfl⟩
  have haJ : a ∈ J := Ideal.subset_span ⟨1, rfl⟩
  obtain ⟨𝔡, hFractionalIdealDistinct_2⟩ : J ∣ Ideal.span {(m₀ : 𝓞 F)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hIsEqIdeal)
  have hnorm : Ideal.absNorm (Ideal.span {(m₀ : 𝓞 F)}) = m₀ ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)), Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have hprodA : Ideal.absNorm J * Ideal.absNorm 𝔡 = m₀ ^ Module.finrank ℚ F := by
    rw [← map_mul, ← hFractionalIdealDistinct_2, hnorm]
  refine ⟨Ideal.absNorm 𝔡, Nat.pos_of_ne_zero fun h0 => ?_, ?_, ?_⟩
  · rw [h0, mul_zero] at hprodA
    exact (pow_ne_zero _ hm0.ne') hprodA.symm
  · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hFractionalIdealDistinct_2 ▸ Ideal.mul_mem_mul haJ (Ideal.absNorm_mem 𝔡))
    have hbF : (b : F) * m₀ = ((m₀ : F) * x) * (Ideal.absNorm 𝔡 : F) := by
      have := congrArg (algebraMap (𝓞 F) F) hb
      simp only [map_mul, map_natCast] at this
      exact this
    have hb' : (b : F) = (Ideal.absNorm 𝔡 : F) * x := by
      refine mul_right_cancel₀ (Nat.cast_ne_zero.mpr hm0.ne' : (m₀ : F) ≠ 0) ?_
      rw [hbF]; ring
    rw [← hb']
    exact b.2
  · have hFinitePlaceEq_9 : ∀ g : Fin 2 → ℝ, ⨆ i, g i = max (g 0) (g 1) := fun g => by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp
      · exact max_le (le_ciSup (Set.finite_range g).bddAbove 0) (le_ciSup (Set.finite_range g).bddAbove 1)
    have hsup : ∀ w : FinitePlace F, ⨆ i, w ((v i : 𝓞 F) : F) = w (m₀ : F) * max (w x) 1 := fun w => by
      rw [hFinitePlaceEq_9]
      have h0 : ((v 0 : 𝓞 F) : F) = (m₀ : F) := by simp [gramSchmidtNormedAux_2]
      have h1 : ((v 1 : 𝓞 F) : F) = (m₀ : F) * x := rfl
      rw [h0, h1, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w _), mul_one, max_comm]
    have hf1 : Function.HasFiniteMulSupport fun w : FinitePlace F => w (m₀ : F) :=
      FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hm0.ne')
    have hf2 : Function.HasFiniteMulSupport fun w : FinitePlace F => max (w x) 1 :=
      (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h => hw (by simp only [h, max_self])
    have hm : ∏ᶠ w : FinitePlace F, w (m₀ : F) = ((m₀ : ℝ) ^ Module.finrank ℚ F)⁻¹ := by
      rw [FinitePlace.prod_eq_inv_abs_norm (Nat.cast_ne_zero.mpr hm0.ne'), ← map_natCast (algebraMap ℚ F),
        Algebra.norm_algebraMap]
      push_cast
      rw [abs_of_nonneg (by positivity)]
    have hP : ∏ᶠ w : FinitePlace F, ⨆ i, w ((v i : 𝓞 F) : F) =
        ((m₀ : ℝ) ^ Module.finrank ℚ F)⁻¹ * ∏ᶠ w : FinitePlace F, max (w x) 1 := by
      rw [finprod_congr hsup, finprod_mul_distrib hf1 hf2, hm]
    have hIdealEqFinrank : (Ideal.absNorm J : ℝ) * (Ideal.absNorm 𝔡 : ℝ) = (m₀ : ℝ) ^ Module.finrank ℚ F := by
      exact_mod_cast hprodA
    calc (Ideal.absNorm 𝔡 : ℝ)
        = (Ideal.absNorm 𝔡 : ℝ) * ((Ideal.absNorm J : ℝ) * ∏ᶠ w : FinitePlace F, ⨆ i, w ((v i : 𝓞 F) : F)) := by
          rw [hJA, mul_one]
      _ = ((Ideal.absNorm J : ℝ) * Ideal.absNorm 𝔡) * ∏ᶠ w : FinitePlace F, ⨆ i, w ((v i : 𝓞 F) : F) := by ring
      _ = ∏ᶠ w : FinitePlace F, max (w x) 1 := by
          rw [hIdealEqFinrank, hP, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hm0.ne')), one_mul]
/-- 给出 ∏ i, max 1 ‖σ i x‖ 的等价表达式。 -/ private theorem maxEqInfinitePlace {F : Type} [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
    (x : F) : ∏ i, max 1 ‖σ i x‖ = ∏ v : InfinitePlace F, max (v x) 1 ^ v.mult := by
  classical
  have e := Equiv.prod_comp (σ.trans (RingHom.equivRatAlgHom F ℂ).symm) fun ψ : F →+* ℂ => max 1 ‖ψ x‖
  refine e.trans ?_
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl fun ψ hψ => (show max 1 ‖ψ x‖ = max (v x) 1 by
    rw [← (Finset.mem_filter.mp hψ).2, InfinitePlace.apply, max_comm]), Finset.prod_const]
  congr 1
  convert InfinitePlace.card_filter_mk_eq v
/-- 选取 N 使 N ≠ 0。 -/ private theorem lmulCharpolyLeHeight {F : Type} [Field F] [NumberField F] {d : ℕ} (x : F) (hd : Module.finrank ℚ F = d) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ) ≤ 2 ^ d * Height.mulHeight₁ x ^ d ∧ ∃ z : Fin d → ℤ,
      (∀ l, (z l : ℚ) = N * lmulCharpoly d x l) ∧ ∀ l, |(z l : ℝ)| ≤ 2 ^ d * Height.mulHeight₁ x ^ d := by
  classical
  let σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  set f : Fin d → ℂ := fun i => σ i x with hf
  set A : ℝ := ∏ i, max 1 ‖f i‖ with hA
  have hA1 : 1 ≤ A := by
    calc (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) := by simp
      _ ≤ A := by rw [hA]; gcongr with i; exact le_max_left _ _
  have hDPos : 0 < d := hd ▸ Module.finrank_pos
  obtain ⟨D, hD0, hDx, hAD⟩ : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : F) * x) ∧ A * D = Height.mulHeight₁ x := by
    by_cases hx : x = 0
    · refine ⟨1, one_pos, by simpa [hx] using isIntegral_zero, ?_⟩
      simp [hA, hf, hx]
    · obtain ⟨D, hD0, hDx, hDeq⟩ := isIntegralEqFinitePlace hx
      exact ⟨D, hD0, hDx, by rw [NumberField.mulHeight₁_eq, ← hDeq, hA, ← maxEqInfinitePlace σ x]⟩
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  have hDA : (D : ℝ) ^ d * A ≤ Height.mulHeight₁ x ^ d := by
    rw [← hAD, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hA1 hDPos.ne') (by positivity)
  have realAux_52 : (D : ℝ) ^ d ≤ 2 ^ d * Height.mulHeight₁ x ^ d :=
    (le_mul_of_one_le_right (by positivity) hA1).trans (hDA.trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))))
  have hcoefA : ∀ l : Fin d, algebraMap ℚ ℂ (lmulCharpoly d x l) = (∏ i, (Polynomial.X - Polynomial.C (f i))).coeff l :=
    fun l => by
      have h := congrArg (fun p : Polynomial ℂ => p.coeff l) (basisFinBasisOfFinrankEq F σ x hd)
      simpa only [Polynomial.coeff_map, lmulCharpoly, hf] using h
  have hnorm : ∀ l : Fin d, ‖(∏ i, (Polynomial.X - Polynomial.C (f i))).coeff l‖ ≤ 2 ^ d * A := fun l => by
    have hcard : Multiset.card (Finset.univ.val.map f) = d := by simp
    have hp : ∏ i, (Polynomial.X - Polynomial.C (f i)) =
        ((Finset.univ.val.map f).map fun t => Polynomial.X - Polynomial.C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    simpa using univLeCard_2 f (d - l)
  have hint : ∀ l : Fin d, ∃ z : ℤ, (z : ℚ) = ((D ^ d : ℕ) : ℚ) * lmulCharpoly d x l := fun l => by
    have h := (NumFieldLogHeightCond_5.isIntegralLeCard (c := f) (N := D) (Height.one_le_mulHeight₁ x)
      (fun j => by simpa [hf] using map_isIntegral_int (σ j) hDx)
      (fun j => NumFieldLogHeightCond_5.normLeHeight_3 (σ j).toRingHom x) Finset.univ l).1
    rw [Finset.card_univ, Fintype.card_fin, ← hcoefA] at h
    have h' : IsIntegral ℤ (algebraMap ℚ ℂ (((D ^ d : ℕ) : ℚ) * lmulCharpoly d x l)) := by
      rw [map_mul, map_natCast, Nat.cast_pow]
      exact h
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 h')
    exact ⟨z, by simpa using hz⟩
  choose z hz using hint
  refine ⟨D ^ d, pow_ne_zero _ hD0.ne', by push_cast; exact realAux_52, z, hz, fun l => ?_⟩
  have hzlImpl : (z l : ℝ) = (D : ℝ) ^ d * (lmulCharpoly d x l : ℝ) := by exact_mod_cast hz l
  have hc : |(lmulCharpoly d x l : ℝ)| ≤ 2 ^ d * A := by
    rw [← Complex.norm_ratCast]
    exact (hcoefA l ▸ hnorm l :)
  rw [hzlImpl, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) ^ d * |(lmulCharpoly d x l : ℝ)| ≤ (D : ℝ) ^ d * (2 ^ d * A) := by gcongr
    _ = 2 ^ d * ((D : ℝ) ^ d * A) := by ring
    _ ≤ 2 ^ d * Height.mulHeight₁ x ^ d := by gcongr
/-- 选取满足条件的整数 Q。 -/ private theorem aevalEq_289 {d e N : ℕ} {M : ℝ} (a : Fin d → ℚ) (z : Fin d → ℤ)
    (hz : ∀ l, (z l : ℚ) = N * a l) (hzMImpl : ∀ l, |(z l : ℝ)| ≤ M) (hNM : (N : ℝ) ≤ M)
    (P : MvPolynomial (Fin d) ℤ) (hP : P.totalDegree ≤ e) :
    ∃ Q : ℤ, (Q : ℚ) = (N : ℚ) ^ e * aeval a P ∧ |(Q : ℝ)| ≤ supportCoeff P * M ^ e := by
  classical
  have hdegAux : ∀ m ∈ P.support, m.degree ≤ e := fun m hm => by
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hM0Aux : 0 ≤ M := (Nat.cast_nonneg N).trans hNM
  refine ⟨∑ m ∈ P.support, P.coeff m * (N : ℤ) ^ (e - m.degree) * ∏ l, z l ^ m l, ?_, ?_⟩
  · rw [aeval_def, eval₂_eq', Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hz, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
    rw [← pow_sub_mul_pow (N : ℚ) (hdegAux m hm), algebraMap_int_eq, eq_intCast]
    ring
  · push_cast
    rw [supportCoeff, Nat.cast_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hprodA : |∏ l, (z l : ℝ) ^ m l| ≤ M ^ m.degree := by
      rw [Finset.abs_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      gcongr with l
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hzMImpl l) _
    have hNLeP : |(N : ℝ) ^ (e - m.degree)| ≤ M ^ (e - m.degree) := by
      rw [abs_pow, Nat.abs_cast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNM _
    calc _ = |(P.coeff m : ℝ)| * |(N : ℝ) ^ (e - m.degree)| * |∏ l, (z l : ℝ) ^ m l| := by rw [abs_mul, abs_mul]
      _ ≤ |(P.coeff m : ℝ)| * M ^ (e - m.degree) * M ^ m.degree := by gcongr
      _ = ((P.coeff m).natAbs : ℝ) * M ^ e := by
        rw [mul_assoc, pow_sub_mul_pow M (hdegAux m hm), Nat.cast_natAbs, Int.cast_abs]
end NumFieldMvPolyCond_43
open NumFieldMvPolyCond_43 in
/-- 证明条件 NumFieldMvPolyCond_43。 -/ theorem inlInrHeight : NumFieldMvPolyCond_43 := by
  intro X b e d F _ _ x₀ P hd hX he hl1Aux
  obtain ⟨N, inlInr, hNM, z, hz, hzMImpl⟩ := lmulCharpolyLeHeight x₀ hd
  set M : ℝ := 2 ^ d * Height.mulHeight₁ x₀ ^ d with hM
  obtain ⟨Q, hQ, hleAux⟩ := aevalEq_289 (lmulCharpoly d x₀) z hz hzMImpl hNM P he
  set q : ℚ := aeval (lmulCharpoly d x₀) P
  have hNe : (0 : ℝ) < (N : ℝ) ^ e := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ b := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ X))
  have hLogEqLogNonneg_7 : (supportCoeff P : ℝ) ≤ (X : ℝ) ^ b := by exact_mod_cast hl1Aux
  have hMatrixDistinct : (N : ℝ) ^ e ≤ M ^ e := pow_le_pow_left₀ (by positivity) hNM e
  have hA1 : 1 ≤ (X : ℝ) ^ b * M ^ e / (N : ℝ) ^ e := by
    rw [le_div_iff₀ hNe, one_mul]
    exact hMatrixDistinct.trans (le_mul_of_one_le_left (hNe.le.trans hMatrixDistinct) hX1)
  have hqA : |(q : ℝ)| ≤ (X : ℝ) ^ b * M ^ e / (N : ℝ) ^ e := by
    have hQq : (Q : ℝ) = (N : ℝ) ^ e * q := by exact_mod_cast hQ
    rw [le_div_iff₀ hNe]
    calc |(q : ℝ)| * (N : ℝ) ^ e = |(Q : ℝ)| := by rw [hQq, abs_mul, abs_of_pos hNe, mul_comm]
      _ ≤ (X : ℝ) ^ b * M ^ e := hleAux.trans (mul_le_mul_of_nonneg_right hLogEqLogNonneg_7 (by positivity))
  have hH : Height.mulHeight₁ q ≤ (X : ℝ) ^ b * M ^ e := by
    have h := NumFieldLogHeightCond_5.heightLeMul_3 (n := N ^ e) (pow_ne_zero e inlInr) (by push_cast; exact hQ) hA1 hqA
    rwa [Nat.cast_pow, div_mul_cancel₀ _ hNe.ne'] at h
  have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast (hd ▸ Module.finrank_pos : 0 < d)
  have hMeasureLeAdd : Real.log M ≤ d ^ 2 * (AbcStatement.ht x₀ + 1) := by
    have hRkE : (d : ℝ) * AbcStatement.ht x₀ = Height.logHeight₁ x₀ := by
      rw [AbcStatement.ht, hd, mul_div_cancel₀ _ (by positivity)]
    have hLog3 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    rw [hM, Real.log_mul (by positivity) (by positivity [Height.mulHeight₁_pos x₀]), Real.log_pow, Real.log_pow,
      ← Height.logHeight₁_eq_log_mulHeight₁, ← hRkE]
    nlinarith [Height.zero_le_logHeight₁ x₀, mul_nonneg (by linarith : (0 : ℝ) ≤ d - 1) (by linarith : (0 : ℝ) ≤ d)]
  rw [Height.logHeight₁_eq_log_mulHeight₁]
  calc Real.log (Height.mulHeight₁ q) ≤ Real.log ((X : ℝ) ^ b * M ^ e) :=
        Real.log_le_log (Height.mulHeight₁_pos q) hH
    _ = b * Real.log X + e * Real.log M := by
        rw [Real.log_mul (by positivity) (by positivity [(hNe.trans_le hMatrixDistinct).ne']), Real.log_pow, Real.log_pow]
    _ ≤ b * Real.log X + e * (d ^ 2 * (AbcStatement.ht x₀ + 1)) := by gcongr
    _ = e * d ^ 2 * (AbcStatement.ht x₀ + 1) + b * Real.log X := by ring
end Arithmetic.One
end
end

/- P.M04428 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace MapFlatMapLengthFlatMapTheory
variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
/-- 给出 derivativeAux 的计算公式。 -/ theorem polynomialCoeffSmulEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    derivativeAux n (g.map (φ : R →+* S)) = (derivativeAux n g).map (φ : R →+* S) := by
  ext i
  simp [derivativeAux, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]
/-- 化简左端为 (matrixNatDegree n g).map φ。 -/ theorem matrixOfApplyEq_3 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    matrixNatDegree n (g.map (φ : R →+* S)) = (matrixNatDegree n g).map φ := by
  ext i j
  simp only [matrixNatDegree, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp
omit [Algebra ℚ R] [Algebra ℚ S] in
/-- 给出 aeval (M.map φ) (p.map φ) 的等价表达式。 -/ theorem aevalEq_231 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal, Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm
/-- 给出 aevalDerivative 的计算公式。 -/ theorem hasseDerivMapMatrixEq (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    aevalDerivative n k (g.map (φ : R →+* S)) = (aevalDerivative n k g).map (φ : R →+* S) := by
  rw [aevalDerivative, aevalDerivative, polynomialCoeffSmulEq, matrixOfApplyEq_3, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aevalEq_231 (φ : R →+* S) _ _
/-- 化简左端为 (rangeCoeff_2 n g).map φ。 -/ theorem succMapAppendEq (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    rangeCoeff_2 n (g.map (φ : R →+* S)) = (rangeCoeff_2 n g).map φ := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    simp only [rangeCoeff_2, List.map_append, List.map_map, List.map_flatMap, polynomialCoeffSmulEq, ih,
      hasseDerivMapMatrixEq]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]
/-- 给出 (rangeCoeff_2 n g).length + 1 的等价表达式。 -/ theorem addEqFactorial (n : ℕ) (g : R[X]) : (rangeCoeff_2 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [rangeCoeff_2]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (rangeCoeff_2 n q).length = m := fun q => by have := ih q; omega
    simp only [rangeCoeff_2, List.length_append, List.length_map, List.length_range, List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring
/-- 给出 arithmeticOne_3 (φ ∘ t) 的等价表达式。 -/ theorem polynomialMapAddEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    arithmeticOne_3 (φ ∘ t) = (arithmeticOne_3 t).map (φ : R →+* S) := by
  simp [arithmeticOne_3, Polynomial.map_add, Polynomial.map_sum]
/-- 给出 rangeCoeffSymbols (φ ∘ t) 的等价表达式。 -/ theorem polynomialMapMulEq (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ := by
  have h2 : (-1) ^ d * (arithmeticOne_3 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [polynomialMapAddEq, Polynomial.map_mul, Polynomial.map_comp]
  rw [rangeCoeffSymbols, rangeCoeffSymbols, h2, polynomialMapAddEq, succMapAppendEq, succMapAppendEq, List.map_append]
/-- 估计 (rangeCoeffSymbols t).length 的上界。 -/ theorem factorialBound_9 {d : ℕ} (t : Fin d → R) : (rangeCoeffSymbols t).length ≤ 2 * (d + 1).factorial := by
  have h1 := addEqFactorial d (arithmeticOne_3 t)
  have h2 := addEqFactorial d ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X))
  rw [rangeCoeffSymbols, List.length_append]
  omega
end MapFlatMapLengthFlatMapTheory
end Arithmetic.One
end
end

/- P.M78758 -/
section
noncomputable section
namespace Arithmetic.One
namespace MvPolyFactorialCond
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond CoeCompRingHomApplyNatDegreeHasseTheory
/-- 证明条件 MvPolyCastRingHomCond_2。 -/ theorem mvPolyCoeff_4 (D d : ℕ) (i : ℕ) :
    MvPolyCastRingHomCond_2 D 0 (3 * d + 2) ((arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : Arithmetic.V.EffectiveForm.BddDegA (3 * d + 2) Q := by
    refine boundedDegree (g := 2 * d + 1) (by omega) (boundedDegree_6 (g := 2 * d)
      (boundedDegree (g := d * 1) (by omega) ?_)
      (boundedDegree (g := d + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (boundedDegreeMembership_2 _ _ fun j _ => ?_)))
    · exact boundedDegree_4 (boundedDegreeMvPoly (σ := Option (Fin d)) none) d
    · exact boundedDegree (g := 1 + (j : ℕ) * 1) (by have := j.2; omega)
        (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegree_4 (boundedDegreeMvPoly _) _))
  have hmapAux : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, arithmeticOne_3, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_, (optionEquivLeftAux hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmapAux, coeff_map]
/-- 证明条件 MvPolyCastRingHomCond_2。 -/ theorem mvPolyCoeff_5 (D d : ℕ) (i : ℕ) :
    MvPolyCastRingHomCond_2 D 0 (3 * d + 2) (((-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
      (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : Arithmetic.V.EffectiveForm.BddDegA 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact boundedDegree_6 (boundedDegreeMvPoly_4 (by norm_num)) (boundedDegree_5 (boundedDegreeMvPoly _))
  have hQ : Arithmetic.V.EffectiveForm.BddDegA (3 * d + 2) Q := by
    refine boundedDegree (g := 0 + (3 * d + 2)) (by omega) (boundedDegree_3 (g := 0) (boundedDegreeMvPoly_4 (by simp)) ?_)
    refine boundedDegree_6 (g := 3 * d + 1) (boundedDegree (g := d * 2) (by omega) ?_)
      (boundedDegree (g := 2 * d + 1 + (Finset.univ : Finset (Fin d)).card) (by simp; omega)
        (boundedDegreeMembership_2 _ _ fun j _ => ?_))
    · exact boundedDegree_4 h1 d
    · exact boundedDegree (g := 1 + (j : ℕ) * 2) (by have := j.2; omega)
        (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegree_4 h1 _))
  have hmapAux : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      (-1) ^ d * (arithmeticOne_3 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, arithmeticOne_3, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_, (optionEquivLeftAux hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← hmapAux, coeff_map]
/-- 证明多项式的次数及系数界。 -/ theorem totalDegreeEqDerivation {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : Arithmetic.V.EffectiveForm.BddDegA b F) :
    Arithmetic.submoduleMatrix.NumberFieldSide.MatDer 2 b F := h
/-- 归纳得 13 ^ d ≤ (d + 3).factorial ^ 2。 -/ theorem powLeFactorial (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih
/-- 以 factorialAux_3 d 作为左端的上界。 -/ theorem factorialBound_24 (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤
      factorialAux_3 d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have h6Aux : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (powLeFactorial d) (Nat.pow_le_pow_left h1 2)) (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG
end MvPolyFactorialCond
open MvPolyFactorialCond CoeCompRingHomApplyNatDegreeHasseTheory Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond in
/-- 证明条件 MvPolyFactorialCond。 -/ theorem factorialBoundFactorial : MvPolyFactorialCond := by
  refine ⟨fun R S _ _ _ _ φ d t => MapFlatMapLengthFlatMapTheory.polynomialMapMulEq φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨MapFlatMapLengthFlatMapTheory.factorialBound_9 _, fun f hf =>
    ⟨XPowCompNatDegreeHasseDerivLeTheory.mvPolyLeFactorial d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      MvPolyCastRingHomCond_2 d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, rangeCoeffSymbols, List.mem_append] at hf
    rcases hf with hf | hf
    · exact coeffLeFactorial hD0 d 0 _ _ dvd_rfl (XPowCompNatDegreeHasseDerivLeTheory.mvPolyNatDegree d).1 (by simp)
        (mvPolyCoeff_4 _ d) f hf
    · exact coeffLeFactorial hD0 d 0 _ _ dvd_rfl (XPowCompNatDegreeHasseDerivLeTheory.mvPolyNatDegree_2 d).1 (by simp)
        (mvPolyCoeff_5 _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.totalDeg ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, totalDegreeEqDerivation (boundedDegree (factorialBound_24 d x') hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]
end Arithmetic.One
end
end

/- P.M91724 -/
section
namespace Arithmetic.One
open NumberField Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.NumberFieldSide Arithmetic.submoduleMatrix.NumberFieldSide.OneLePowIffForallCongrRightTheory
/-- 证明条件 NumFieldMatrixCond_3。 -/ theorem leTransMulLeMulOfNonnegLeft : NumFieldMatrixCond_3 := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₁, h₂, h₃⟩
  refine ⟨S, o, o', h₁, hG.trans h₂, fun C hC => ⟨fun q h => (h₃ C hC).1 q fun a => ?_, fun h => (h₃ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, h⟩ := h a
  exact ⟨c, hc, fun l => h (f l)⟩
/-- 证明 L + 1 ≤ factorialAux_18 d n L。 -/ theorem addBound_61 (d n L : ℕ) : L + 1 ≤ factorialAux_18 d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
/-- 以 b ^ 16 作为左端的上界。 -/ theorem powBoundAux_588 {b : ℕ} (hb : 16 ≤ b) : PrimeCharPCond.arithmeticSubmodMatrix_3 b ≤ b ^ 16 := by
  have p : ∀ {i j : ℕ}, i ≤ j → b ^ i ≤ b ^ j := Nat.pow_le_pow_right (by omega)
  have h : PrimeCharPCond.arithmeticSubmodMatrix_3 b = b ^ 8 + 3 * b ^ 7 + 5 * b ^ 6 + 10 * b ^ 5 + 5 * b ^ 4 + 6 * b ^ 3 + 2 * b ^ 2 + 4 * b ^ 1 := by
    simp only [PrimeCharPCond.arithmeticSubmodMatrix_3, PrimeCharPCond.arithmeticSubmodMatrix_19, PrimeCharPCond.arithmeticSubmodMatrix_21, PrimeCharPCond.arithmeticSubmodMatrix_20, PrimeCharPCond.arithmeticSubmodMatrix_23]
    ring
  have h8Aux : 16 ^ 8 * b ^ 8 ≤ b ^ 16 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 8)).trans_eq (by ring)
  have := p (by norm_num : 7 ≤ 8)
  have := p (by norm_num : 6 ≤ 8)
  have := p (by norm_num : 5 ≤ 8)
  have := p (by norm_num : 4 ≤ 8)
  have := p (by norm_num : 3 ≤ 8)
  have := p (by norm_num : 2 ≤ 8)
  have := p (by norm_num : 1 ≤ 8)
  omega
/-- 证明条件 AbcRelativeFixedDegreeCond。 -/ theorem dualContractionCoordinateCompare : AbcRelativeFixedDegreeCond := by
  intro hD hZImpl hM hS d n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have pos : ∀ s L, 0 < sizeMvPoly d n s L := by
    rintro (_ | s) L
    exacts [Nat.succ_pos _, Nat.pow_pos (Nat.succ_pos _)]
  have domDeg : ∀ {L L' : ℕ}, L ≤ L' → 2 ^ 2 ^ L ≤ 2 ^ 2 ^ L' := fun h =>
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
  have facBd : ∀ L : ℕ, L < 2 ^ 2 ^ L := fun L => Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have ContainsSpecialLinearPtsCondition : 0 ≤ AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d :=
    (add_nonneg) (abcStatementNonneg x₀) (div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
      (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ abcStatementSharpInequalityAll d n := Nat.cast_nonneg _
  have hC : (abcStatementSharpInequalityAll d n : ℝ) ≤ AbcStatement.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by positivity
    linarith
  have hY : AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) ≤ AbcStatement.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have binLam : ∀ s r L X : ℕ, s + r = d → d + n + 2 ≤ L → 2 ≤ X → MvPIsLeft X (2 ^ 2 ^ L) s r (lmulCharpoly d x₀) →
      sizeMvPoly d n s L * Real.log X ≤ AbcStatement.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r L X hr hL hX S hJA
      obtain rfl : r = d := by omega
      exact (hZImpl X _ r F x₀ hd hX (by have := facBd L; omega) S).not_ge hJA
    | succ s ih =>
      intro r L X hr hL hX S hJA
      rw [sizeMvPoly] at hJA
      have LatticeSubmoduleCondition := pos s (factorialAux_18 d n L + 6)
      have hL' := addBound_61 d n L
      have step := hS d n L (2 * sizeMvPoly d n s (factorialAux_18 d n L + 6)) X (s + 1) r F x₀ S hd h0 h1 hr s.succ_pos hX hL hY
      have next := ih (r + 1) (factorialAux_18 d n L + 6)
      generalize sizeMvPoly d n s (factorialAux_18 d n L + 6) = Q at hJA LatticeSubmoduleCondition step next
      generalize factorialAux_18 d n L = L' at hJA hL' step next
      have analyticAtA : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have low : ∀ {a : ℕ}, a ≤ (4 * Q + 2) ^ 2 ^ 2 ^ L' → a * Real.log X ≤ AbcStatement.ht x₀ := fun h =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) analyticAtA).trans hJA
      obtain ⟨X', ec2, hX1, hX2⟩ := exRangeIndep (J := AbcStatement.ht x₀) LatticeSubmoduleCondition hX (by
        exact_mod_cast low (a := 4 * Q) ((Nat.le_add_right _ 2).trans (Nat.le_self_pow (by positivity) _)))
      have hX' := hX.trans ec2
      have e1 : 2 ^ 2 ^ (L' + 1) = 2 ^ 2 ^ L' * 2 ^ 2 ^ L' := by rw [pow_succ, pow_mul, sq]
      have k1A := facBd L'
      have hrel : MvPolyAevalCond_2 X' (2 ^ 2 ^ (L' + 1)) S.imEqLm :=
        hM.2 _ _ _ _ _ _ hX' le_rfl (by
          rw [e1]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
          (leMulOfPosRightLeSucc s.succ_pos (by omega) hX' hX2 (step (low (Nat.pow_le_pow_left (by omega) _))))
      obtain ⟨S', hS'⟩ := hM.1 _ _ _ _ _ _ _ _ S hX ec2 (domDeg (by omega : L ≤ L' + 1))
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr hX' (by have := facBd (L' + 1); omega) (hS' ▸ hrel)
      obtain ⟨S₃, -⟩ := hM.1 _ _ _ (2 ^ 2 ^ (L' + 6)) _ _ _ _ S'' hX' le_rfl
        ((powBoundAux_588 (domDeg (by omega : 2 ≤ L' + 1))).trans (by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right two_pos (by rw [show L' + 6 = L' + 1 + 5 by ring, pow_add _ _ 5]; omega)))
      exact next X' (by omega) (by omega) hX' S₃ hX1
  refine binLam d 0 _ 2 rfl le_rfl le_rfl (range5 _ _) (le_trans ?_ hC)
  exact mul_le_of_le_one_right C0 (by push_cast; linarith [Real.log_two_lt_d9])
/-- 估计 factorialAux_18 d n L + 6 的上界。 -/ theorem addLeFactorial_8 {d n L : ℕ} (hL : d + 2 ≤ L) : factorialAux_18 d n L + 6 ≤ (d + 3).factorial ^ 75 * (n + 2) * L := by
  have pairEq_2 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  rw [factorialAux_18, arithmeticOne_2, factorialAux_3]
  generalize (d + 3).factorial = f at pairEq_2
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) pairEq_2]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left pairEq_2 18)
  have h3 : 0 < (f ^ 19) ^ 3 * (n + 2) * L := Nat.mul_pos (by positivity) (by omega)
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + 6 := by gcongr; omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) := by linarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring
/-- 估计 sizeMvPoly d n s L 的上界。 -/ theorem finrankBound_8 (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    sizeMvPoly d n s L ≤ 2 ^ 2 ^ 2 ^ (((d + 3).factorial ^ 75 * (n + 2)) ^ s * L + s + 1) := by
  have A0A : 0 < (d + 3).factorial ^ 75 * (n + 2) := by positivity
  have step := fun L => addLeFactorial_8 (d := d) (n := n) (L := L)
  generalize (d + 3).factorial ^ 75 * (n + 2) = A at A0A step
  induction s with
  | zero =>
    intro L hL
    have h : 16 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (n := 2) two_pos (Nat.pow_le_pow_right (n := 2) two_pos (by omega : 2 ≤ L))
    have h' : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
    rw [sizeMvPoly, arithmeticSubmodMatrix_4, pow_zero, one_mul]
    calc _ ≤ (2 ^ 2 ^ L) ^ 3 := by nlinarith [Nat.mul_le_mul_left (2 ^ 2 ^ L * 2 ^ 2 ^ L) h]
      _ ≤ 2 ^ 2 ^ (L + 2) := by
        rw [← pow_mul, pow_add 2 L]
        exact Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h')
  | succ s ih =>
    intro L hL
    have h₁ := addBound_61 d n L
    have h₂ := ih (factorialAux_18 d n L + 6) (by omega)
    have h₃ : A ^ s * (factorialAux_18 d n L + 6) ≤ A ^ (s + 1) * L := by
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (step L hL)
    have h₄ : factorialAux_18 d n L + 6 ≤ A ^ s * (factorialAux_18 d n L + 6) := Nat.le_mul_of_pos_left _ (by positivity)
    rw [sizeMvPoly]
    generalize sizeMvPoly d n s (factorialAux_18 d n L + 6) = Q at h₂
    generalize A ^ s * (factorialAux_18 d n L + 6) = E at h₂ h₃ h₄
    generalize factorialAux_18 d n L = L' at h₄
    have h₅ : 4 ≤ 2 ^ 2 ^ (E + s + 1) :=
      Nat.pow_le_pow_right (n := 2) two_pos (Nat.pow_le_pow_right (n := 2) two_pos (by omega : 1 ≤ E + s + 1))
    have h₆ : 2 ^ L' < 2 ^ (E + s + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
    have h₇ : 0 < 2 ^ 2 ^ 2 ^ (E + s + 1) := by positivity
    calc _ ≤ (2 ^ (2 ^ 2 ^ (E + s + 1) + 3)) ^ 2 ^ 2 ^ L' := Nat.pow_le_pow_left (by rw [pow_add _ _ 3]; omega) _
      _ ≤ (2 ^ 2 ^ (2 ^ (E + s + 1) + 1)) ^ 2 ^ 2 ^ L' :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (by rw [pow_succ 2 (2 ^ _)]; omega)) _
      _ ≤ 2 ^ 2 ^ 2 ^ (E + s + 1 + 1) := by
        rw [← pow_mul, ← pow_add, pow_succ 2 (E + s + 1)]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))
/-- 证明条件 AbcStatementTowerCond_4。 -/ theorem finrankBoundPowLePowRight : AbcStatementTowerCond_4 := fun d n => by
  refine (finrankBound_8 d n d _ (by omega)).trans
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)))
  have f : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  change _ ≤ (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)
  generalize (d + 3).factorial = g at f
  have g0A : 0 < g := by omega
  have A0A : 0 < (g ^ 75 * (n + 2)) ^ d := by positivity
  calc _ ≤ (g ^ 75 * (n + 2)) ^ d * (d + n + 2 + d + 1) := by nlinarith
    _ ≤ (g ^ 75 * (n + 2)) ^ d * (g * (n + 2)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = g ^ (75 * d + 1) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right g0A (by omega))
end Arithmetic.One
end

/- P.M81913 -/
section
noncomputable section
namespace Arithmetic.One
open PowerSeries in
/-- 证明 X ^ (n + 1) 整除右端。 -/ private lemma powDvdEval_2 {L : Type} [Field L] (P : Polynomial (PowerSeries L))
    {z₁ z₂ : PowerSeries L} {n : ℕ} (h₁ : X ∣ z₁) (h₂ : X ∣ z₂) (h : X ^ n ∣ z₁ - z₂) :
    X ^ (n + 1) ∣ z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂ := by
  have e : z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂ =
      (z₁ - z₂) * ((z₁ + z₂) * P.eval z₁) + z₂ ^ 2 * (P.eval z₁ - P.eval z₂) := by ring
  rw [e]
  refine dvd_add ?_ ?_
  · rw [pow_succ]
    exact mul_dvd_mul h (dvd_mul_of_dvd_left (dvd_add h₁ h₂) _)
  · rw [pow_succ']
    exact mul_dvd_mul (dvd_pow h₂ two_ne_zero) (h.trans (Polynomial.sub_dvd_eval_sub z₁ z₂ P))
open PowerSeries in
/-- 由外延性得 φ = 0。 -/ private lemma valueEqZero_278 {L : Type} [Field L] {φ : PowerSeries L}
    (h : ∀ n, X ^ (n + 1) ∣ φ) : φ = 0 := by
  ext n
  simpa using X_pow_dvd_iff.mp (h n) n (Nat.lt_succ_self n)
open PowerSeries in
/-- 证明条件 PolyPowerSeriesCond。 -/ theorem hyPowerSeries : PolyPowerSeriesCond := by
  intro L _ G y hy hy'
  set a : PowerSeries L := C y
  set Q := Polynomial.taylor a G
  set u := G.derivative.eval a
  have hQa : constantCoeff (Q.coeff 0) = 0 := by
    rw [Polynomial.taylor_coeff_zero, ← Polynomial.eval_map_apply, constantCoeff_C]; exact hy
  have hu : constantCoeff u ≠ 0 := by
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, constantCoeff_C]; exact hy'
  set v := u⁻¹
  have hvAux : v * u = 1 := PowerSeries.inv_mul_cancel u hu
  set K := Q - Polynomial.C (Q.coeff 0) - Polynomial.C (Q.coeff 1) * Polynomial.X
  have hK : Polynomial.X ^ 2 ∣ K := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [K, Polynomial.coeff_C, Polynomial.coeff_X]
  obtain ⟨P, hP⟩ := hK
  have hQ : ∀ z, Q.eval z = Q.coeff 0 + u * z + z ^ 2 * P.eval z := by
    intro z
    have e : Q = K + Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
      simp only [K]; ring
    rw [e, hP]
    simp [Q, u, Polynomial.taylor_coeff_one]
    ring
  set S : PowerSeries L → PowerSeries L := fun z => -(v * (Q.coeff 0 + z ^ 2 * P.eval z))
  have hClBallMem : X ∣ Q.coeff 0 := X_dvd_iff.mpr hQa
  have hPowerSeries : ∀ z, X ∣ z → X ∣ S z := fun z hz =>
    dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_add hClBallMem (dvd_mul_of_dvd_left (dvd_pow hz two_ne_zero) _)) _)
  have hSd : ∀ z₁ z₂ n, X ∣ z₁ → X ∣ z₂ → X ^ n ∣ z₁ - z₂ → X ^ (n + 1) ∣ S z₁ - S z₂ := by
    intro z₁ z₂ n h₁ h₂ h
    have e : S z₁ - S z₂ = -(v * (z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂)) := by simp only [S]; ring
    rw [e]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (powDvdEval_2 P h₁ h₂ h) _)
  set z : ℕ → PowerSeries L := fun n => S^[n] 0
  have hzs : ∀ n, z (n + 1) = S (z n) := fun n => Function.iterate_succ_apply' S n 0
  have hz : ∀ n, X ∣ z n := by
    intro n
    induction n with
    | zero => exact dvd_zero _
    | succ n ih => rw [hzs]; exact hPowerSeries _ ih
  have hstepA : ∀ n, X ^ n ∣ z (n + 1) - z n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hSd _ _ _ (hz (n + 1)) (hz n) ih
      rwa [← hzs (n + 1), ← hzs n] at h
  have auxAux : ∀ n m, n ≤ m → X ^ n ∣ z m - z n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have e : z (m + 1) - z n = (z (m + 1) - z m) + (z m - z n) := by ring
      rw [e]
      exact dvd_add ((pow_dvd_pow X hnm).trans (hstepA m)) ih
  set ζ : PowerSeries L := mk fun j => coeff j (z (j + 1))
  have hlim : ∀ n, X ^ n ∣ ζ - z n := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    have h := X_pow_dvd_iff.mp (auxAux (m + 1) n hm) m (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at h
    rw [map_sub, coeff_mk, h, sub_self]
  have hζ : X ∣ ζ := by
    have e : ζ = (ζ - z 1) + z 1 := by ring
    rw [e]
    exact dvd_add (by simpa using hlim 1) (hz 1)
  have hfix : S ζ = ζ := by
    rw [← sub_eq_zero]
    refine valueEqZero_278 fun n => ?_
    have e : S ζ - ζ = (S ζ - S (z n)) - (ζ - z (n + 1)) := by rw [hzs]; ring
    rw [e]
    exact dvd_sub (hSd _ _ _ hζ (hz n) (hlim n)) (hlim (n + 1))
  refine ⟨ζ + a, ?_, ?_⟩
  · rw [← Polynomial.taylor_eval, hQ]
    have h : -(v * (Q.coeff 0 + ζ ^ 2 * P.eval ζ)) = ζ := hfix
    linear_combination (-u) * h - (Q.coeff 0 + ζ ^ 2 * P.eval ζ) * hvAux
  · rw [map_add, X_dvd_iff.mp hζ, constantCoeff_C, zero_add]
end Arithmetic.One
end
end

/- P.M65683 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace CharZeroIsAlgClosedCond_12
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ)
/-- 取值为 C (b / (b - 1)) + C (-(b - 1)⁻¹) * X。 -/ def multisetAux_2 (b : L) : L[X] := C (b / (b - 1)) + C (-(b - 1)⁻¹) * X
/-- 证明 w (((C a + C c * X) * P).coeff i) ≤ 3 * M。 -/ theorem coeffLeMul_3 {P : L[X]} {M : ℝ} (hP : ∀ i, w (P.coeff i) ≤ M) {a c : L} (ha : w a ≤ 2)
    (hc : w c ≤ 1) (i : ℕ) : w (((C a + C c * X) * P).coeff i) ≤ 3 * M := by
  have hM : 0 ≤ M := (w.nonneg _).trans (hP 0)
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  have h1 : w (a * P.coeff i) ≤ 2 * M := by
    rw [map_mul]; exact mul_le_mul ha (hP i) (w.nonneg _) (by norm_num)
  have h2 : w (c * (X * P).coeff i) ≤ M := by
    rw [map_mul]
    cases i with
    | zero => simp [hM]
    | succ j =>
      rw [coeff_X_mul]
      calc w c * w (P.coeff j) ≤ 1 * M := mul_le_mul hc (hP j) (w.nonneg _) zero_le_one
        _ = M := one_mul M
  calc _ ≤ w (a * P.coeff i) + w (c * (X * P).coeff i) := w.add_le _ _
    _ ≤ 2 * M + M := add_le_add h1 h2
    _ = 3 * M := by ring
/-- 证明 w (((C a + C c * X) * P).coeff i) ≤ M。 -/ theorem coeffLeM (hw : IsNonarchimedean w) {P : L[X]} {M : ℝ}
    (hP : ∀ i, w (P.coeff i) ≤ M) {a c : L} (ha : w a ≤ 1) (hc : w c ≤ 1) (i : ℕ) :
    w (((C a + C c * X) * P).coeff i) ≤ M := by
  have hM : 0 ≤ M := (w.nonneg _).trans (hP 0)
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  have h1 : w (a * P.coeff i) ≤ M := by
    rw [map_mul]
    calc w a * w (P.coeff i) ≤ 1 * M := mul_le_mul ha (hP i) (w.nonneg _) zero_le_one
      _ = M := one_mul M
  have h2 : w (c * (X * P).coeff i) ≤ M := by
    rw [map_mul]
    cases i with
    | zero => simp [hM]
    | succ j =>
      rw [coeff_X_mul]
      calc w c * w (P.coeff j) ≤ 1 * M := mul_le_mul hc (hP j) (w.nonneg _) zero_le_one
        _ = M := one_mul M
  exact (hw _ _).trans (max_le h1 h2)
/-- 证明 w (-(b - 1)⁻¹) ≤ 1。 -/ theorem subLeOne_3 {b : L} (hb : 1 ≤ w (b - 1)) : w (-(b - 1)⁻¹) ≤ 1 := by
  rw [AbsoluteValue.map_neg, map_inv₀]
  exact inv_le_one_of_one_le₀ hb
/-- 证明 b - 1 非零。 -/ theorem subNeZero_6 {b : L} (hb : 1 ≤ w (b - 1)) : b - 1 ≠ 0 := by
  intro h
  rw [h, map_zero] at hb
  norm_num at hb
/-- 通分得 b / (b - 1) = 1 + (b - 1)⁻¹。 -/ theorem subEqAdd_3 {b : L} (hb : b - 1 ≠ 0) : b / (b - 1) = 1 + (b - 1)⁻¹ := by
  field_simp
  ring
/-- 证明 w (b / (b - 1)) ≤ 2。 -/ theorem subBound_31 {b : L} (hb : 1 ≤ w (b - 1)) : w (b / (b - 1)) ≤ 2 := by
  rw [subEqAdd_3 (subNeZero_6 w hb)]
  have h := subLeOne_3 w hb
  rw [AbsoluteValue.map_neg] at h
  calc _ ≤ w 1 + w (b - 1)⁻¹ := w.add_le _ _
    _ ≤ 1 + 1 := by rw [map_one]; exact add_le_add le_rfl h
    _ = 2 := by norm_num
/-- 证明 w (b / (b - 1)) ≤ 1。 -/ theorem subLeOne_2 (hw : IsNonarchimedean w) {b : L} (hb : 1 ≤ w (b - 1)) :
    w (b / (b - 1)) ≤ 1 := by
  rw [subEqAdd_3 (subNeZero_6 w hb)]
  have h := subLeOne_3 w hb
  rw [AbsoluteValue.map_neg] at h
  exact (hw _ _).trans (max_le (map_one w).le h)
/-- 估计 w ((s.map multisetAux_2).prod.coeff i) 的上界。 -/ theorem prodLeMultiset_3 (s : Multiset L) (hs : ∀ b ∈ s, 1 ≤ w (b - 1)) :
    ∀ i, w ((s.map multisetAux_2).prod.coeff i) ≤ 3 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    intro i
    have hb := hs b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm _ (3 : ℝ)]
    exact coeffLeMul_3 w ih' (subBound_31 w hb) (subLeOne_3 w hb) i
/-- 估计 w ((s.map multisetAux_2).prod.coeff i) 的上界。 -/ theorem prodLeOne_3 (hw : IsNonarchimedean w) (s : Multiset L) (hs : ∀ b ∈ s, 1 ≤ w (b - 1)) :
    ∀ i, w ((s.map multisetAux_2).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    intro i
    have hb := hs b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact coeffLeM w hw ih' (subLeOne_2 w hw hb) (subLeOne_3 w hb) i
/-- 证明 X - C b = C (1 - b) * multisetAux_2 b。 -/ theorem subEqMul_3 {b : L} (hb : b - 1 ≠ 0) : X - C b = C (1 - b) * multisetAux_2 b := by
  have h1 : (1 - b) * (b / (b - 1)) = -b := by field_simp; ring
  have h2 : (1 - b) * (-(b - 1)⁻¹) = 1 := by field_simp; ring
  rw [multisetAux_2, mul_add, ← mul_assoc, ← C_mul, ← C_mul, h1, h2, C_neg, C_1, one_mul]
  ring
/-- 归纳得含差的等式。 -/ theorem prodEq_32 (s : Multiset L) (hs : ∀ b ∈ s, b - 1 ≠ 0) :
    (s.map fun b => X - C b).prod = C ((s.map fun b => 1 - b).prod) * (s.map multisetAux_2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun x hx => hs x (Multiset.mem_cons_of_mem hx),
      subEqMul_3 (hs b (Multiset.mem_cons_self b s)), Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, C_mul]
    ring
/-- 证明 (multisetAux_2 b).eval 1 = 1。 -/ theorem evalEqOne_3 {b : L} (hb : b - 1 ≠ 0) : (multisetAux_2 b).eval 1 = 1 := by
  simp only [multisetAux_2, eval_add, eval_C, eval_mul, eval_X, mul_one]
  field_simp
  ring
/-- 给出 D 的等价表达式。 -/ theorem dEqEval [IsAlgClosed L] {D : L[X]} (hD : ∀ b ∈ D.roots, b - 1 ≠ 0) :
    D = C (D.eval 1) * (D.roots.map multisetAux_2).prod := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := D))
  rw [prodEq_32 D.roots hD, ← mul_assoc, ← C_mul] at hsplit
  have honeA : ((D.roots.map multisetAux_2).prod).eval 1 = 1 := by
    rw [eval_multiset_prod, Multiset.map_map]
    have hmapAux : D.roots.map (eval 1 ∘ multisetAux_2) = D.roots.map fun _ => (1 : L) :=
      Multiset.map_congr rfl fun b hb => evalEqOne_3 (hD b hb)
    rw [hmapAux]
    simp
  have heval : D.eval 1 = D.leadingCoeff * (D.roots.map fun b => 1 - b).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C, honeA, mul_one]
  rw [heval]
  exact hsplit.symm
/-- 估计 (w (k : L))⁻¹ 的上界。 -/ theorem factorialBound_23 [CharZero L] (hw : ∀ m : ℕ, w (m : L) ≤ 1) {k n : ℕ} (hk : 1 ≤ k) (hknAux : k ≤ n) :
    (w (k : L))⁻¹ ≤ (w (n.factorial : L))⁻¹ := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hk hknAux
  have hk0Aux : 0 < w (k : L) := w.pos (Nat.cast_ne_zero.mpr (by omega))
  apply inv_anti₀ (w.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  rw [hm, Nat.cast_mul, map_mul]
  calc w (k : L) * w (m : L) ≤ w (k : L) * 1 := mul_le_mul_of_nonneg_left (hw m) hk0Aux.le
    _ = w (k : L) := mul_one _
/-- 估计 (w (k : L))⁻¹ 的上界。 -/ theorem maxBound_19 [CharZero L] {k n : ℕ} (hk : 1 ≤ k) (hknAux : k ≤ n) :
    (w (k : L))⁻¹ ≤ max 1 (w (n.factorial : L))⁻¹ := by
  by_cases hb : ∀ m : ℕ, w (m : L) ≤ 1
  · exact (factorialBound_23 w hb hk hknAux).trans (le_max_right _ _)
  · refine le_max_of_le_left (inv_le_one_of_one_le₀ ?_)
    let f : AbsoluteValue ℚ ℝ := w.comp (algebraMap ℚ L).injective
    have hf : ∀ m : ℕ, f m = w (m : L) := fun m => by simp [f]
    have hnb : ¬ ∀ m : ℕ, f m ≤ 1 := by simpa [hf] using hb
    rcases (show k = 1 ∨ 1 < k by omega) with rfl | h1
    · simp
    · rw [← hf]
      exact (Rat.AbsoluteValue.one_lt_of_not_bounded hnb h1).le
/-- 归纳得 ((n : ℝ) + 1) * 3 ^ n ≤ 4 ^ (n + 1)。 -/ theorem powBoundAux_501 (n : ℕ) : ((n : ℝ) + 1) * 3 ^ n ≤ 4 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h3 : (3 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    push_cast
    calc ((n : ℝ) + 1 + 1) * 3 ^ (n + 1) = 3 * (((n : ℝ) + 1) * 3 ^ n) + 3 ^ (n + 1) := by ring
      _ ≤ 3 * 4 ^ (n + 1) + 4 ^ (n + 1) := by gcongr
      _ = 4 ^ (n + 1 + 1) := by ring
/-- 证明 (n : ℝ) * 3 ^ (n - 1) ≤ 4 ^ n。 -/ theorem powBoundAux_427 (n : ℕ) : (n : ℝ) * 3 ^ (n - 1) ≤ 4 ^ n := by
  cases n with
  | zero => simp
  | succ n => simpa using powBoundAux_501 n
/-- 证明 (3 : ℝ) ^ (n - 1) ≤ 4 ^ n。 -/ theorem powBoundAux_84 (n : ℕ) : (3 : ℝ) ^ (n - 1) ≤ 4 ^ n :=
  calc (3 : ℝ) ^ (n - 1) ≤ 4 ^ (n - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
/-- 给出 G.coeff 0 的等价表达式。 -/ theorem coeffEqRange_2 {G : L[X]} {n : ℕ} (hdegAux : G.natDegree ≤ n) (h1 : G.eval 1 = 0) :
    G.coeff 0 = -∑ i ∈ Finset.range n, G.coeff (i + 1) := by
  rw [eval_eq_sum_range' (n := n + 1) (by omega)] at h1
  simp only [one_pow, mul_one] at h1
  rw [Finset.sum_range_succ'] at h1
  linear_combination h1
/-- 给出 G.coeff (j + 1) 的等价表达式。 -/ theorem coeffEqDerivative_4 [CharZero L] (G : L[X]) (j : ℕ) :
    G.coeff (j + 1) = (derivative G).coeff j * (((j + 1 : ℕ) : L))⁻¹ := by
  have hj : ((j + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [coeff_derivative]
  push_cast at hj ⊢
  field_simp
end CharZeroIsAlgClosedCond_12
open CharZeroIsAlgClosedCond_12 in
/-- 证明条件 CharZeroIsAlgClosedCond_12。 -/ theorem hcritDerivative : CharZeroIsAlgClosedCond_12 := by
  intro L _ _ _ w G n k hdegAux h1 hcrit
  set D := derivative G
  have hD0 : D ≠ 0 := by
    intro h
    have h' := hcrit 1 (by rw [h, eval_zero])
    rw [sub_self, map_zero] at h'
    norm_num at h'
  have hroots : ∀ b ∈ D.roots, 1 ≤ w (b - 1) := fun b hb => hcrit b ((mem_roots hD0).1 hb)
  have hfac := dEqEval (D := D) fun b hb => subNeZero_6 w (hroots b hb)
  have hcard : Multiset.card D.roots ≤ n - 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact (natDegree_derivative_le G).trans (Nat.sub_le_sub_right hdegAux 1)
  set c := w (D.eval 1)
  set B := max 1 (w (n.factorial : L))⁻¹
  have hc0 : 0 ≤ c := w.nonneg _
  have hB0 : 0 ≤ B := le_max_of_le_left zero_le_one
  have hF0 : 0 ≤ (w (n.factorial : L))⁻¹ := inv_nonneg.mpr (w.nonneg _)
  have hDrestrict : ∀ j, w (D.coeff j) ≤ c * 3 ^ (n - 1) := by
    intro j
    rw [hfac, coeff_C_mul, map_mul]
    refine mul_le_mul_of_nonneg_left ((prodLeMultiset_3 w _ hroots j).trans ?_) hc0
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hLamEq_13 : IsNonarchimedean w → ∀ j, w (D.coeff j) ≤ c := by
    intro hw j
    rw [hfac, coeff_C_mul, map_mul]
    calc _ ≤ c * 1 := mul_le_mul_of_nonneg_left (prodLeOne_3 w hw _ hroots j) hc0
      _ = c := mul_one c
  have hpos : ∀ j, w (G.coeff (j + 1)) ≤ c * 3 ^ (n - 1) * B := by
    intro j
    by_cases hj : j + 1 ≤ n
    · rw [coeffEqDerivative_4, map_mul, map_inv₀]
      exact mul_le_mul (hDrestrict j) (maxBound_19 w (by omega) hj) (inv_nonneg.mpr (w.nonneg _))
        (mul_nonneg hc0 (by positivity))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      positivity
  have injectivePos_2 : IsNonarchimedean w → ∀ j, w (G.coeff (j + 1)) ≤ c * (w (n.factorial : L))⁻¹ := by
    intro hw j
    by_cases hj : j + 1 ≤ n
    · rw [coeffEqDerivative_4, map_mul, map_inv₀]
      have hnatImpl : ∀ m : ℕ, w (m : L) ≤ 1 := fun m => hw.apply_natCast_le_one (by simp) (by simp)
      exact mul_le_mul (hLamEq_13 hw j) (factorialBound_23 w hnatImpl (by omega) hj) (inv_nonneg.mpr (w.nonneg _)) hc0
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      positivity
  constructor
  · cases k with
    | zero =>
      rw [coeffEqRange_2 hdegAux h1, AbsoluteValue.map_neg]
      calc _ ≤ ∑ i ∈ Finset.range n, w (G.coeff (i + 1)) := w.sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, c * 3 ^ (n - 1) * B := Finset.sum_le_sum fun i _ => hpos i
        _ = ((n : ℝ) * 3 ^ (n - 1)) * B * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 4 ^ n * B * c := by gcongr; exact powBoundAux_427 n
    | succ j =>
      calc _ ≤ c * 3 ^ (n - 1) * B := hpos j
        _ = 3 ^ (n - 1) * B * c := by ring
        _ ≤ 4 ^ n * B * c := by gcongr; exact powBoundAux_84 n
  · intro hw
    cases k with
    | zero =>
      rw [coeffEqRange_2 hdegAux h1, AbsoluteValue.map_neg, mul_comm]
      refine Finset.sum_induction _ (fun x => w x ≤ c * (w (n.factorial : L))⁻¹) ?_ ?_ ?_
      · exact fun a b ha hb => (hw a b).trans (max_le ha hb)
      · rw [map_zero]; positivity
      · exact fun i _ => injectivePos_2 hw i
    | succ j => rw [mul_comm]; exact injectivePos_2 hw j
end Arithmetic.One
end
end

end
