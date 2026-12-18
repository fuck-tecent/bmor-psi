import Conjectures.Goldbach.AlreadSumProduct.AbcStatementSettings
import Conjectures.Goldbach.AlreadSumProduct.DivisorialForms
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination
import Conjectures.Goldbach.AlreadSumProduct.VojtaBoundAssembly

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

/-! 在正特征下利用权与次数逐步消元。由切空间的基或低高度关系得到高度界。比较维特分量的高度。 -/

/- P.M23744 -/
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
/-- 证明 Finsupp.weight w b = ∑ v, b v * w v。 -/ theorem finsuppEqInl {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • w i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]
/-- 化简左端为 ∏ v, (1 - x ^ w v)⁻¹。 -/ theorem finsuppEqProd {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← WVD.prodEq_9, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [finsuppEqInl, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul, mul_comm]
/-- 化简左端为 ∏ j ∈ Finset.range n, h j。 -/ theorem prodEqRange {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n
/-- 估计 ∑ j ∈ Finset.range n, p ^ (j + 1) 的上界。 -/ theorem rangeLePow_3 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ∑ j ∈ Finset.range n, p ^ (j + 1) ≤ 2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]
/-- 证明给定的维特向量界。 -/ theorem eNNReal_9 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * eNNReal_3 p (m := m) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b := by
  unfold eNNReal_3
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b =
        Finsupp.weight (analyticAtMatrix p) b + Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      simp only [finsuppEqInl, mul_add, Finset.sum_add_distrib]
    have isUnitAux_123 : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
    have hPowNeENNReal : (2 : ℝ≥0∞) ^ l ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have isUnitAux_124 : (2 : ℝ≥0∞) ^ y ≠ 0 := pow_ne_zero _ two_ne_zero
    have hPowNeENNReal_2 : (2 : ℝ≥0∞) ^ y ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hlowAux : ((2 : ℝ≥0∞) ^ l)⁻¹ ≤ x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
      calc ((2 : ℝ≥0∞) ^ l)⁻¹ = x ^ (l * p ^ m) := by
            rw [mul_comm, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ x ^ (Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ m) := pow_le_pow_of_le_one zero_le hx1 h.le
        _ = x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
            rw [pow_add, mul_comm y, pow_mul, hx, ENNReal.inv_pow]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ y * (2 ^ l * (2 ^ l)⁻¹) := by
            rw [ENNReal.mul_inv_cancel isUnitAux_123 hPowNeENNReal, mul_one]
        _ ≤ 2 ^ y * (2 ^ l * (x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * (2 ^ y)⁻¹)) := by gcongr
        _ = 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * (2 ^ y * (2 ^ y)⁻¹) := by ring
        _ = 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by rw [ENNReal.mul_inv_cancel isUnitAux_124 hPowNeENNReal_2, mul_one]
    rw [hw, pow_add]
    calc (2 : ℝ≥0∞) ^ y * x ^ Finsupp.weight (analyticAtMatrix p) b
        ≤ 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * x ^ Finsupp.weight (analyticAtMatrix p) b := by gcongr
      _ = 2 ^ l * (x ^ Finsupp.weight (analyticAtMatrix p) b * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by ring
  · simp
/-- 证明给定的维特向量界。 -/ theorem finsuppBound_10 (p : ℕ) [Fact p.Prime] {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b := by
  rw [finsuppEqProd, finsuppEqProd]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ analyticAtMatrix p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : mvPolynomialWittVector_3 p i v = p ^ ((v.2 : ℕ) + 1) := if_pos h.1
      have hW : analyticAtMatrix p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos hp _
      have hg := WVD.powBoundAux_117 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (Nat.succ_pos _) hq)
      rw [if_pos h, if_pos h, hD, hW, show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) + p ^ ((v.2 : ℕ) + 1) =
        ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have hptAux : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptAux]
      convert hg using 1 <;> ring
    · rw [if_neg h, if_neg h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac : ∀ k : ℕ, ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1) with hBall2
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((n + 1).factorial : ℝ≥0∞) * x ^ E := by
    rw [prodEqRange i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1)))]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prodEqRange i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    beta_reduce
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hprodA := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at hprodA
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + 1) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + 1) * (2 * p ^ n) := Nat.mul_le_mul_left _ (rangeLePow_3 (by omega) n)
      _ = 2 * (n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hmp
      _ = p ^ (n + 1) := by ring
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    rw [← hx]; exact pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top n.factorial)]
  calc _ = ((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹ := by
        rw [Nat.factorial_succ]; push_cast; ring
    _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹)) := by gcongr
    _ = 2 * (((n + 1).factorial : ℝ≥0∞) * x ^ E *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹) := by ring
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ analyticAtMatrix p v)⁻¹) :=
        by first | (gcongr; done) | (gcongr; exact hprodA)
    _ = _ := by ring
end Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
open Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2 in
/-- 证明条件 ENNRealENNRealCond_2。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeArith_5 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2 p := by
  intro p _
  unfold Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
  intro s l x hp _ hx1 hx i y
  have h1 := eNNReal_9 p (l := l) (y := y) hx1.le hx i
  have h2 := finsuppBound_10 p (Nat.two_pow_pos l) hp hx1 hx i
  have h3 : Arithmetic.submoduleMatrix.elim2.eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (Arithmetic.submoduleMatrix.elim2.analyticAtMatrix p) b := by
    simp [Arithmetic.submoduleMatrix.elim2.eNNReal_3]
  rw [h3]
  refine h1.trans ?_
  rw [show (2 : ℝ≥0∞) ^ l = ((2 ^ l : ℕ) : ℝ≥0∞) by norm_num]
  exact h2
end
end

/- P.M52316 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 证明条件 WVD.ToSum.Z n w。 -/ theorem ltOfLtOfLe_5 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WVD.ToSum.Z m w) :
    WVD.ToSum.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)
/-- 用维特向量定义 addSubgroupWittVector_2。 -/ def addSubgroupWittVector_2 (n : ℕ) : AddSubgroup (WittVector p S) :=
  { carrier := {w | WVD.ToSum.Z n w}
  , add_mem' hx hy := (WVD.depSR.coeff17 hx hy).1
    zero_mem' l _ := by simp
    neg_mem' {w} hw := by
      have e := WittVector.eq_iterate_verschiebung hw
      intro l hl
      show (-w).coeff l = 0
      rw [e, ← iterate_map_neg]
      exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl }
variable (p S) in
/-- 用维特向量定义 wittVector_85。 -/ def wittVector_85 [CharP S p] : WVD.MulSubgroups (WittVector p S) where
  F x := addSubgroupWittVector_2 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := ltOfLtOfLe_5 (by omega) (WVD.ToSum.Z.mul ha hb)
/-- 证明 (wittVector_85 p S).F 单调。 -/ theorem monotoneWittVector_6 [CharP S p] : Monotone (wittVector_85 p S).F :=
  fun _ _ hxy _ hw => ltOfLtOfLe_5 (by omega) hw
/-- 证明 (x + y).coeff n = x.coeff n + y.coeff n。 -/ theorem coeffEq_214 {n : ℕ} (x y : WittVector p S) (hy : WVD.ToSum.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WVD.ToSum.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [selA, if_neg (not_not.2 hl)]
  have hs := WVD.depSR.coeff17 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [selA, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, selA, selA, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]
/-- 归纳得 WVD.ToSum.Z n (∑ i ∈ s, f i) 等条件。 -/ theorem coeffEq_215 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WVD.ToSum.Z n (f i)) :
    WVD.ToSum.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WVD.depSR.coeff17 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩
/-- 给出 (z * w).coeff n 的等价表达式。 -/ theorem coeffEq_139 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WVD.ToSum.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]
/-- 化简左端为 (eval₂ c a Q).coeff 0。 -/ theorem evalEq_179 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WVD.depSR.algIndepEqZero j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WVD.depSR.algIndepEqZero j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WVD.depSR.wittVecE26 j (a i)
  exact WVD.wittIffCoeff.1 h 0 (Nat.zero_le j)
/-- 证明所列各项系数条件。 -/ theorem subsemiringDepEqCoeff_2 (a : WittVector p S) (j : ℕ) :
    WVD.ToSum.Z (j + 1) (a - WVD.depSR.algIndepEqZero j a) ∧ (a - WVD.depSR.algIndepEqZero j a).coeff (j + 1) = a.coeff (j + 1) := by
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have htrAux : WVD.depSR.algIndepEqZero j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [selA]
    simp [WVD.depSR.algIndepEqZero]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WVD.depSR.algIndepEqZero j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [htrAux]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [selA, if_neg (by omega)]
  · rw [selA, if_pos (by omega)]
end Arithmetic.submoduleMatrix.elim2
open MvPolynomial Arithmetic.submoduleMatrix.elim2 in
/-- 证明条件 ArithSubmodMatrixCond_17。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeArith_4 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_17 p := by
  intro p _
  unfold Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_17 Arithmetic.submoduleMatrix.elim2.CharPWittVectorCond
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WVD.depSR.algIndepEqZero j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZImpl : ∀ i, WVD.ToSum.Z (j + 1) (h i) := fun i => (subsemiringDepEqCoeff_2 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittVector_85 p S) 0 (j + 1) P.totalDegree t h P monotoneWittVector_6
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      ltOfLtOfLe_5 (by simp) (hZImpl i)⟩) le_rfl).2
  have hAevalEq_67 : t + h = a := by funext i; simp [hh]
  rw [hAevalEq_67] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hGt_15 : WVD.ToSum.Z (j + 2) R := ltOfLtOfLe_5 (by simp; omega) hT'
  have htermA : ∀ i ∈ (Finset.univ : Finset σ), WVD.ToSum.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => ltOfLtOfLe_5 (by simp) (WVD.ToSum.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (hZImpl i))
  have hsum := coeffEq_215 Finset.univ _ (j + 1) htermA
  have hY := WVD.depSR.coeff17 hsum.1 (ltOfLtOfLe_5 (by omega) hGt_15)
  have ePImpl : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [ePImpl, coeffEq_214 _ _ hY.1, hY.2, hsum.2, hGt_15 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffEq_139 _ _ (hZImpl i), ht, evalEq_179, (subsemiringDepEqCoeff_2 (a i) j).2]
end
end

/- P.M41491 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD
variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]
/-- 用有限和定义 mvPolyAux_421。 -/ def mvPolyAux_421 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel
/-- 给出 mvPolyAux_421 c a h P 的等价表达式。 -/ theorem mvPolyEqEval_14 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    mvPolyAux_421 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl
/-- 规定 eval₂ c a P ∈ Ψ.F (κ * d) 等条件。 -/ def EvalPderivCond_3 (c : Λ →+* W) (Ψ : MulSubgroups W) (κ δ : ℕ) (a h : σ → W) (d : ℕ) (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    mvPolyAux_421 c a h P ∈ Ψ.F (κ * d - 2 * δ)
variable {c : Λ →+* W} {Ψ : MulSubgroups W} {κ δ : ℕ} {a h : σ → W}
/-- 证明条件 EvalPderivCond_3。 -/ theorem EvalPderivCond_3.add {d : ℕ} {P Q : MvPolynomial σ Λ} (hP : EvalPderivCond_3 c Ψ κ δ a h d P)
    (hQ : EvalPderivCond_3 c Ψ κ δ a h d Q) : EvalPderivCond_3 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2
/-- 证明条件 EvalPderivCond_3 c Ψ κ δ a h d 0。 -/ theorem EvalPderivCond_3.zero (d : ℕ) : EvalPderivCond_3 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp
/-- 证明条件 EvalPderivCond_3 c Ψ κ δ a h e P。 -/ theorem EvalPderivCond_3.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : EvalPderivCond_3 c Ψ κ δ a h d P) : EvalPderivCond_3 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde) (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩
/-- 证明条件 EvalPderivCond_3 c Ψ κ δ a h 0 (C r)。 -/ theorem arithmeticSubmodMatrix_39 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) : EvalPderivCond_3 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [mvPolyEqEval_14]
/-- 证明条件 EvalPderivCond_3。 -/ theorem EvalPderivCond_3.genMvPoly (hΨ : Monotone Ψ.F) (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : EvalPderivCond_3 c Ψ κ δ a h d Q) (i : σ) :
    EvalPderivCond_3 c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (integerAux_19 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (integerAux_19 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have hrem : mvPolyAux_421 c a h (X i * Q) =
        (a i + h i) * mvPolyAux_421 c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [mvPolyEqEval_14, mvPolyEqEval_14, hsum, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X,
        Pi.add_apply]
      ring
    rw [hrem]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR) (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)
/-- 归纳得条件 EvalPderivCond_3。 -/ theorem EvalPderivCond_3.succPowSucc_4 (hΨ : Monotone Ψ.F) (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : EvalPderivCond_3 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    EvalPderivCond_3 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.genMvPoly hΨ integerAux_19 i
/-- 归纳得条件 EvalPderivCond_3。 -/ theorem sumGtMonom (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    EvalPderivCond_3 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact arithmeticSubmodMatrix_39 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.succPowSucc_4 hΨ integerAux_19 x b
/-- 证明条件 MvPolyMonotoneCond。 -/ theorem asSumSumInduction : MvPolyMonotoneCond := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc integerAux_19 hg
  have hP : EvalPderivCond_3 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (EvalPderivCond_3 c Ψ κ δ a h g) (fun _ _ => EvalPderivCond_3.add)
      (EvalPderivCond_3.zero g) fun m hm => ?_
    exact (sumGtMonom hΨ hc integerAux_19 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [mvPolyEqEval_14] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M34452 -/
section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial
section Lemmas
/-- 归纳得 x ^ k ∈ Φ.F k。 -/ private theorem TotalTop.comapLinMap {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) {x : R}
    (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx
/-- 归纳得左端属于 Φ.F (∑ i ∈ t, e i)。 -/ private theorem TotalTop.prodDep2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) {ι : Type}
    (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 证明 finIdx ^ N * ξ ^ d ∈ Φ.F e。 -/ private theorem TotalTop.powMemSpace_2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H)
    {ξ finIdx : R} (hξ : ξ * finIdx = 1) (h₁ : ξ ∈ Φ.F 1) (h₂ : finIdx ∈ Φ.F 1) {N d e : ℕ} (hle : d ≤ N + e)
    (hgeAux : N ≤ d + e) : finIdx ^ N * ξ ^ d ∈ Φ.F e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : finIdx ^ N * ξ ^ (N + k) = ξ ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm finIdx, hξ, one_pow, one_mul]
    rw [hk]
    exact Φ.mono (by omega) (Φ.comapLinMap h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : finIdx ^ (d + k) * ξ ^ d = finIdx ^ k := by
      rw [pow_add, mul_comm (finIdx ^ d), mul_assoc, ← mul_pow, mul_comm finIdx, hξ, one_pow, mul_one]
    rw [hk]
    exact Φ.mono (by omega) (Φ.comapLinMap h₂ k)
variable (p : ℕ) [Fact p.Prime]
/-- 证明含幂的等式。 -/ theorem prodEqFinsupp_2 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) = ∏ i, ξ i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  classical
  rw [Finsupp.prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [mvPolynomialWittVector_3, Ne.symm hi]) (by simp)]
  rw [mvPolynomialWittVector_3, if_pos rfl, ← pow_mul, mul_comm]
/-- 给出代入值的等价表达式。 -/ theorem aevalEqMonom_2 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul]
  rw [← prodEqFinsupp_2 p ξ b]
  simp only [Finsupp.prod, map_prod, map_pow]
/-- 证明含多项式取值的等式。 -/ theorem aevalEqCoeff_7 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (Q : mvPolyWittVector_2 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [aevalEqMonom_2, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, zero_mul]
/-- 给出 (aevalAux_8 p ξ finIdx N Q).coeff b 的等价表达式。 -/ theorem aevalEqCoeff_10 {R : Type} [CommRing R] {s m : ℕ} (ξ finIdx : Fin s → R) (N : ℕ) (Q : mvPolyWittVector_2 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aevalAux_8 p ξ finIdx N Q).coeff b = (∏ i, finIdx i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
  rw [aevalAux_8, coeff_C_mul, aevalEqCoeff_7]
/-- 化简左端为 eval₂ f x Q。 -/ theorem evalEq_230 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (ξ finIdx : Fin s → R)
    (hξ : ∀ i, ξ i * finIdx i = 1) (f : R →+* A) (x : Fin s × Fin m → A) (Q : mvPolyWittVector_2 R s m) :
    eval₂ f (fun v => x v * f (finIdx v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) = eval₂ f x Q := by
  have h : (eval₂Hom f fun v : Fin s × Fin m => x v * f (finIdx v.1) ^ p ^ ((v.2 : ℕ) + 1)).comp
      (aeval (R := R) (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v)).toRingHom =
      eval₂Hom f x := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq,
        coe_eval₂Hom, eval₂_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, coe_eval₂Hom,
        eval₂_mul, eval₂_C, eval₂_X]
      rw [map_pow, mul_left_comm, ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one]
  exact RingHom.congr_fun h Q
end Lemmas
end Arithmetic.submoduleMatrix.elim2
open MvPolynomial in
/-- 证明条件 SupportCoeffCond。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeCharP_16 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.SupportCoeffCond p K := by
  intro p _ K _ _ s H m l c w₀ D R _ _ Φ ξ finIdx Q hξ hQ hD
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [mem_support_iff, Arithmetic.submoduleMatrix.elim2.aevalEqCoeff_10] at hb
    have hb' : Q.coeff b ≠ 0 := fun h => hb (by rw [h, zero_mul, mul_zero])
    exact (hQ b (mem_support_iff.mpr hb')).2.1
  · intro b
    rw [Arithmetic.submoduleMatrix.elim2.aevalEqCoeff_10]
    by_cases hb : b ∈ Q.support
    · obtain ⟨hd, -, -⟩ := hQ b hb
      have key : (∏ i, finIdx i) ^ (l * p ^ m) * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (Arithmetic.submoduleMatrix.elim2.mvPolynomialWittVector_3 p i) b) =
          Q.coeff b * ∏ i, (finIdx i ^ (l * p ^ m) * ξ i ^ Finsupp.weight (Arithmetic.submoduleMatrix.elim2.mvPolynomialWittVector_3 p i) b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
        ring
      rw [key]
      refine Φ.mono ?_ (Φ.mul (hD b) (Φ.prodDep2 Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      · simp [Finset.sum_const, mul_assoc]
      · have hi := abs_le.mp (hd i)
        refine Φ.powMemSpace_2 (hξ i).1 (hξ i).2.1 (hξ i).2.2 ?_ ?_
        · zify
          linarith [hi.1, hi.2]
        · zify
          linarith [hi.1, hi.2]
    · have h0 : Q.coeff b = 0 := by simpa using hb
      rw [h0, zero_mul, mul_zero]
      exact (Φ.F _).zero_mem
  · intro A _ f x
    rw [Arithmetic.submoduleMatrix.elim2.aevalAux_8, eval₂_mul, eval₂_C,
      Arithmetic.submoduleMatrix.elim2.evalEq_230 p ξ finIdx (fun i => (hξ i).1), ← mul_assoc, map_pow f (∏ i, finIdx i), ← mul_pow, ← map_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => (hξ i).1), map_one, one_pow, one_mul]
end

/- P.M44856 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 证明两侧 finsuppWeight_6 的值相同。 -/ theorem finsuppWeightEq_4 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    finsuppWeight_6 p g α i₀ (x + y) (b₁ + b₂) = finsuppWeight_6 p g α i₀ x b₁ + finsuppWeight_6 p g α i₀ y b₂ := by
  simp only [finsuppWeight_6, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring
/-- 给出 finsuppWeight_6 p g α i₀ y b 的等价表达式。 -/ theorem finsuppWeightEq_3 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    finsuppWeight_6 p g α i₀ y b = finsuppWeight_6 p g α i₀ x b + (y - x) := by
  simp only [finsuppWeight_6]
  ring
/-- 化简左端为 x。 -/ theorem finsuppWeightEqX {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    finsuppWeight_6 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [finsuppWeight_6]
/-- 给出 finsuppWeight_6 的计算公式。 -/ theorem finsuppWeightEqPow_2 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    finsuppWeight_6 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (arithmeticSubmodMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [finsuppWeight_6, Finsupp.weight_apply, Finsupp.sum_single_index, analyticAtMatrix, mvPolynomialWittVector_3]
/-- 用维特向量定义 addSubgroupAux_51。 -/ def addSubgroupAux_51 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (mvPolyWittVector_2 R s m) :=
  { carrier := {Q | FinsuppWeightCoeffCond p K Φ g α i₀ x Q}
    zero_mem' := by
      intro b
      have e : (0 : mvPolyWittVector_2 R s m).coeff b = 0 := by simp
      exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩
  , add_mem' := by
      intro Q₁ Q₂ h₁ h₂ b
      have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
      refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
      rw [e]
      exact add_mem (h₁ b).2 (h₂ b).2
    neg_mem' := by
      intro Q h b
      have e : (-Q).coeff b = -Q.coeff b := by simp
      refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
      rw [e]
      exact neg_mem (h b).2 }
variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (m g α : ℕ) (i₀ : Fin s)
/-- 证明两组条件等价。 -/ theorem qMemAddSubgroup (x : ℤ) (Q : mvPolyWittVector_2 R s m) :
    Q ∈ addSubgroupAux_51 (p := p) Φ m g α i₀ x ↔ FinsuppWeightCoeffCond p K Φ g α i₀ x Q :=
  Iff.rfl
/-- 证明 (C r : mvPolyWittVector_2 R s m) 属于右端集合。 -/ theorem addSubgroupMembership_39 (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : mvPolyWittVector_2 R s m) ∈ addSubgroupAux_51 (p := p) Φ m g α i₀ D := by
  rw [qMemAddSubgroup]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [finsuppWeightEqX]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩
/-- 证明 (X v : mvPolyWittVector_2 R s m) 属于右端集合。 -/ theorem addSubgroupMembership_26 (v : Fin s × Fin m) :
    (X v : mvPolyWittVector_2 R s m) ∈ addSubgroupAux_51 (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [qMemAddSubgroup]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : finsuppWeight_6 p g α i₀ ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [finsuppWeightEqPow_2]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩
/-- 证明单调性。 -/ theorem monotoneAddSubgroup : Monotone (addSubgroupAux_51 (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [qMemAddSubgroup] at hQ ⊢
  intro b
  have e := finsuppWeightEq_3 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (finsuppWeight_6 p g α i₀ x b).toNat ≤ (finsuppWeight_6 p g α i₀ y b).toNat) (hQ b).2⟩
/-- 证明 a * b 属于右端集合。 -/ theorem addSubgroupMvPoly_8 {x y : ℤ} {a b : mvPolyWittVector_2 R s m} (ha : a ∈ addSubgroupAux_51 (p := p) Φ m g α i₀ x)
    (hb : b ∈ addSubgroupAux_51 (p := p) Φ m g α i₀ y) : a * b ∈ addSubgroupAux_51 (p := p) Φ m g α i₀ (x + y) := by
  rw [qMemAddSubgroup] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (finsuppWeight_6 p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (finsuppWeight_6 p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [finsuppWeightEq_4]
    by_cases h₁ : finsuppWeight_6 p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : finsuppWeight_6 p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (finsuppWeight_6 p g α i₀ x c₁ + finsuppWeight_6 p g α i₀ y c₂).toNat =
        (finsuppWeight_6 p g α i₀ x c₁).toNat + (finsuppWeight_6 p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩
/-- 用维特向量定义 addSubgroupAux_53。 -/ def addSubgroupAux_53 : MulSubgroups (mvPolyWittVector_2 R s m) where
  F := addSubgroupAux_51 (p := p) Φ m g α i₀
  one := by
    simpa using addSubgroupMembership_39 (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := addSubgroupMvPoly_8 (p := p) Φ m g α i₀
/-- 证明条件 MonotoneCond_3 p K。 -/ theorem primeCharP_12 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], MonotoneCond_3 p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨addSubgroupAux_53 (p := p) Φ m g α i₀, monotoneAddSubgroup (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => addSubgroupMembership_39 (p := p) Φ m g α i₀ D r hr, fun v => addSubgroupMembership_26 (p := p) Φ m g α i₀ v⟩
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M34690 -/
section
namespace Arithmetic.submoduleMatrix.elim2
/-- 估计 Module.finrank K U 的上界。 -/ theorem finrankBound_34 {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro hclAux
    have hcl' : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (hclAux n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih hcl'
    have hinAux : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (hclAux a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact hinAux u u.2
    have hkerAux : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← hkerAux, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega
/-- 证明条件 SubmodFinrankCond_5 K。 -/ theorem finrankBoundUniv : ∀ (K : Type) [Field K], SubmodFinrankCond_5 K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := finrankBound_34 st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, hNeA⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => hNeA (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)
end Arithmetic.submoduleMatrix.elim2
end

/- P.M76566 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open scoped ENNReal
/-- 给出 eNNReal_3 的计算公式。 -/ theorem eNNReal_6 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ analyticAtMatrix p v)⁻¹ := by
  rw [← WVD.prodEq_9]
  unfold eNNReal_3
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]
/-- 证明所列各项条件。 -/ theorem eNNReal_14 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [eNNReal_6]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : analyticAtMatrix p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'
/-- 取值为 (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)。 -/ def arithmeticSubmodMatrix_67 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)
/-- 证明 arithmeticSubmodMatrix_67 N ^ N = 2⁻¹。 -/ theorem powEq_246 {N : ℕ} (hN : N ≠ 0) : arithmeticSubmodMatrix_67 N ^ N = 2⁻¹ := by
  unfold arithmeticSubmodMatrix_67
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]
/-- 证明 arithmeticSubmodMatrix_67 N 为正。 -/ theorem valuePos_106 (N : ℕ) : 0 < arithmeticSubmodMatrix_67 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)
/-- 反证得 arithmeticSubmodMatrix_67 N < 1。 -/ theorem oneStrictBound_27 {N : ℕ} (hN : N ≠ 0) : arithmeticSubmodMatrix_67 N < 1 := by
  by_contra h
  have h1 : 1 ≤ arithmeticSubmodMatrix_67 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [powEq_246 hN] at h1
  exact absurd h1 (by norm_num)
end Arithmetic.submoduleMatrix.elim2
/-- 证明条件 ENNRealENNRealCond_4。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeArith_2 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_4 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := Arithmetic.submoduleMatrix.elim2.oneStrictBound_27 hN
  exact ⟨_, Arithmetic.submoduleMatrix.elim2.valuePos_106 _, hx, Arithmetic.submoduleMatrix.elim2.powEq_246 hN,
    Arithmetic.submoduleMatrix.elim2.eNNReal_14 p hx⟩
end
end

/- P.M31079 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 证明条件 ENNRealENNRealCond p。 -/ theorem arithmeticSubmodMatrix_33 (hN : ENNRealENNRealCond_4 p) (hU : ENNRealENNRealCond_3 p) (hL : ENNRealENNRealCond_2 p) : ENNRealENNRealCond p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, hNeA, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, hNeA, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩
/-- 证明条件 ChartVanishingPolynomial p K。 -/ theorem cardCond_33 (hB : CharPMonotoneCond p) (hT : MvPolyMonotoneCond) (hTop : ArithSubmodMatrixCond_17 p)
    (hC : MonotoneCond_3 p K) (hH : MonotoneCondCond_5 p K) (hE : MonotoneCondCond_12 p K) (hLog : SupportCoeffCond p K)
    (hZImpl : SubmodCoeffCond p K) (hN : ENNRealENNRealCond_4 p) (hU : ENNRealENNRealCond_3 p) (hL : ENNRealENNRealCond_2 p)
    (hCt : NcardCondCond_4 p) (hK : SubmodFinrankCond_5 K) (hX : RootWittVectorCond p K) (hA : NcardCondCardCondCond p K) :
    ChartVanishingPolynomial p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog hZImpl (hCt (arithmeticSubmodMatrix_33 p hN hU hL)) hK hX
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M44117 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
/-- 要求存在满足所列约束的 n。 -/ def CharZeroMvPolyCond_61 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] (P : MvPolynomial σ F) (D : ℕ),
  P ≠ 0 → P.totalDegree ≤ D → ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ eval (fun i => (n i : F)) P ≠ 0
/-- 要求存在满足所列约束的 n。 -/ def CharZeroMvPolyCond_81 : Prop := ∀ (k K σ : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] (t : K)
  (z : σ → K) (P : MvPolynomial (Option σ) k) (D : ℕ), P ≠ 0 → P.totalDegree ≤ D →
    aeval (fun o : Option σ => o.elim t z) P = 0 →
      ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ IsIntegral (Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)) t
/-- 规定条件 CharZeroMvPolyCond_81。 -/ def ArithEffectiveFormCond_17 : Prop := CharZeroMvPolyCond_61 → CharZeroMvPolyCond_81
variable (G : ℕ → ℕ)
/-- 要求存在满足所列约束的 n。 -/ def FamAlgIndependentCond_3 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K) (j : ι), E.FamA g c → E.FamA g z → ¬ AlgebraicIndependent (gen c) z →
    ∃ n : ι → ℕ, (∀ i, n i ≤ G g ∧ AlgOfSize (G g) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)
/-- 规定条件 FamAlgIndependentCond_3 G'。 -/ def LiftCond_251 : Prop :=
  ∀ G G', Lift G G' → AlgOfSizeNatAbsCond G → FamAlgIndependentCond_2 G → CharZeroMvPolyCond_81 → FamAlgIndependentCond_3 G'
/-- 要求存在 r 等，使所列约束同时成立。 -/ def MonotoneFamCond : Prop := ∀ (F : ℕ → ℕ), Monotone F → (∀ b, b ≤ F b) → ∀ E : FieldCharZeroCharZeroQuotData,
  (∀ (b : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (j : ι), E.FamA b c → E.FamA b z →
    ¬ AlgebraicIndependent (gen c) z → ∃ n : ι → ℕ, (∀ i, n i ≤ F b ∧ AlgOfSize (F b) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)) →
  ∀ (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K), E.FamA g c → E.FamA g z →
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamA (F^[Fintype.card ι] g) (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)
/-- 规定条件 LiftSpanCond_2。 -/ def LiftCondCond_32 : Prop :=
  CharZeroMvPolyCond_61 → ArithEffectiveFormCond_17 → LiftCond_251 → MonotoneFamCond → LiftSpanCond_2
end Arithmetic.V.EffectiveForm.CardAbs
end
end

/- P.M68537 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
/-- 归纳得所列各项次数条件。 -/ private lemma natDegreeEqCoeff_6 {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (k : ι → ℕ) (hg : ∀ i, (g i).natDegree ≤ 1) :
    (∏ i ∈ S, g i ^ k i).natDegree ≤ ∑ i ∈ S, k i ∧
      (∏ i ∈ S, g i ^ k i).coeff (∑ i ∈ S, k i) = ∏ i ∈ S, (g i).coeff 1 ^ k i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hpowA : (g a ^ k a).natDegree ≤ k a := by
      simpa using Polynomial.natDegree_pow_le_of_le (k a) (hg a)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hpowA ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hpowA ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := k a) (hg a)
/-- 证明所列各项结构映射条件。 -/ private lemma aevalEqAlgebraMap_68 {k A ι : Type} [CommRing k] [CommRing A] [Algebra k A] [Fintype ι]
    (g : ι → Polynomial A) (e : ι → k) (hg : ∀ i, (g i).natDegree ≤ 1)
    (he : ∀ i, (g i).coeff 1 = algebraMap k A (e i)) (f : MvPolynomial ι k) (d : ℕ) (hf : f.totalDegree ≤ d) :
    (aeval g f).natDegree ≤ d ∧
      (aeval g f).coeff d = algebraMap k A (eval e (homogeneousComponent d f)) := by
  classical
  have hmonAux : ∀ s : ι →₀ ℕ, (∏ i, g i ^ s i).natDegree ≤ s.degree ∧
      (∏ i, g i ^ s i).coeff s.degree = algebraMap k A (∏ i, e i ^ s i) := by
    intro s
    have h := natDegreeEqCoeff_6 Finset.univ g (fun i => s i) hg
    rw [Finsupp.degree_eq_sum]
    refine ⟨h.1, ?_⟩
    rw [h.2, map_prod]
    simp [he]
  have hsum : aeval g f = ∑ s ∈ f.support, Polynomial.C (algebraMap k A (f.coeff s)) * ∏ i, g i ^ s i := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Polynomial.algebraMap_apply]
  have hdegAux : ∀ s ∈ f.support, s.degree ≤ d := fun s hs => (le_totalDegree hs).trans hf
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hmonAux s).1.trans (hdegAux s hs))
  · rw [hsum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Polynomial.coeff_C_mul, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    split_ifs with h
    · rw [← h, (hmonAux s).2, map_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hmonAux s).1.trans_lt (lt_of_le_of_ne (hdegAux s hs) h)),
        mul_zero]
/-- 证明 homogeneousComponent P.totalDegree P 非零。 -/ private lemma mvPolyNeZero_5 {k ι : Type} [CommRing k] {P : MvPolynomial ι k}
    (hP : P ≠ 0) : homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  obtain ⟨s, hs, hsdImpl⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP) fun s => s.sum fun _ e => e
  intro h
  have hdegAux : s.degree = P.totalDegree := hsdImpl.symm
  have hc := congrArg (fun p => p.coeff s) h
  exact mem_support_iff.mp hs (by simpa [coeff_homogeneousComponent, hdegAux] using hc)
/-- 证明 eval (c • x) T = c ^ d * eval x T。 -/ private lemma mvPolyEq_5 {k ι : Type} [CommRing k] [Fintype ι] {T : MvPolynomial ι k} {d : ℕ}
    (hT : T.IsHomogeneous d) (c : k) (x : ι → k) : eval (c • x) T = c ^ d * eval x T := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i, s i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hT.degree_eq_sum_deg_support hs).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
/-- 证明两侧 eval 的值相同。 -/ private lemma evalEq_376 {k σ : Type} [CommRing k] (y : σ → k) (T : MvPolynomial (Option σ) k) :
    eval y (bind₁ (fun o : Option σ => o.elim 1 X) T) = eval (fun o : Option σ => o.elim 1 y) T := by
  change eval₂Hom (RingHom.id k) y _ = eval₂Hom (RingHom.id k) _ T
  rw [eval₂Hom_bind₁]
  refine congrArg (fun v => eval₂Hom (RingHom.id k) v T) (funext fun o => ?_)
  cases o <;> simp
/-- 以 T.totalDegree 作为左端的上界。 -/ private lemma bindLeTotalDegree_5 {k σ : Type} [CommRing k] [Nontrivial k] (T : MvPolynomial (Option σ) k) :
    (bind₁ (fun o : Option σ => o.elim 1 X) T).totalDegree ≤ T.totalDegree := by
  classical
  conv_lhs => rw [T.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun o _ => ?_).trans (le_totalDegree hs))
  refine (totalDegree_pow _ _).trans (le_of_le_of_eq (Nat.mul_le_mul_left _ ?_) (mul_one _))
  cases o
  · simp
  · exact (totalDegree_X _).le
/-- 证明左端非零。 -/ private lemma bindNeZero_2 {k σ : Type} [Field k] [Infinite k] [Fintype σ] {T : MvPolynomial (Option σ) k}
    {d : ℕ} (hT : T.IsHomogeneous d) (h0 : T ≠ 0) : bind₁ (fun o : Option σ => o.elim 1 X) T ≠ 0 := by
  intro h
  have hX : (X none : MvPolynomial (Option σ) k) * T = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hx : x none = 0
    · rw [hx, zero_mul]
    · have hxy : x = x none • fun o : Option σ => o.elim 1 fun i => x (some i) / x none := by
        funext o
        cases o <;> simp [hx, mul_div_cancel₀]
      have hvalAux := congrArg (eval fun i => x (some i) / x none) h
      rw [evalEq_376, map_zero] at hvalAux
      rw [hxy, mvPolyEq_5 hT, hvalAux, mul_zero, mul_zero]
  rcases mul_eq_zero.mp hX with hX | hX
  · exact X_ne_zero _ hX
  · exact h0 hX
/-- 证明条件 ArithEffectiveFormCond_17。 -/ theorem infiniteOfInjective_3 : ArithEffectiveFormCond_17 := by
  intro hspecA k K σ _ _ _ _ _ t z P D hP hdegAux oneLeExpExp
  classical
  have : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  have hT : (homogeneousComponent P.totalDegree P).IsHomogeneous P.totalDegree :=
    homogeneousComponent_isHomogeneous _ _
  obtain ⟨n, hn, hNeA⟩ := hspecA k σ _ D (bindNeZero_2 hT (mvPolyNeZero_5 hP))
    ((bindLeTotalDegree_5 _).trans (hT.totalDegree_le.trans hdegAux))
  rw [evalEq_376] at hNeA
  refine ⟨n, hn, ?_⟩
  set A := Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)
  let w : σ → A := fun i => ⟨z i - (n i : K) * t, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let g : Option σ → Polynomial A :=
    fun o => o.elim Polynomial.X fun i => Polynomial.C (n i : A) * Polynomial.X + Polynomial.C (w i)
  let e : Option σ → k := fun o => o.elim 1 fun i => (n i : k)
  have hg : ∀ o, (g o).natDegree ≤ 1 := by
    intro o
    cases o
    · exact Polynomial.natDegree_X_le
    · exact Polynomial.natDegree_linear_le
  have he : ∀ o, (g o).coeff 1 = algebraMap k A (e o) := by
    intro o
    cases o <;> simp [g, e]
  obtain ⟨hDegreeEqWithBot, hCoeffEq_42⟩ := aevalEqAlgebraMap_68 g e hg he P P.totalDegree le_rfl
  have hPolyEq_9 : Polynomial.aeval t (aeval g P) = 0 := by
    have hcomp : ((Polynomial.aeval t).restrictScalars k).comp (aeval g) = aeval fun o : Option σ => o.elim t z := by
      rw [comp_aeval]
      congr 1
      funext o
      cases o <;> simp [g, w]
    have := DFunLike.congr_fun hcomp P
    rw [oneLeExpExp] at this
    simpa using this
  refine ⟨Polynomial.C (algebraMap k A (eval e (homogeneousComponent P.totalDegree P))⁻¹) * aeval g P, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one P.totalDegree
      ((Polynomial.natDegree_C_mul_le _ _).trans hDegreeEqWithBot) ?_
    rw [Polynomial.coeff_C_mul, hCoeffEq_42, ← map_mul, inv_mul_cancel₀ hNeA, map_one]
  · rw [Polynomial.eval₂_mul]
    exact mul_eq_zero_of_right _ (by rwa [Polynomial.aeval_def] at hPolyEq_9)
end Arithmetic.V.EffectiveForm.CardAbs
end
end

/- P.M77993 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
namespace MonotoneFamCond
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 证明加入新坐标后的代数关系界。 -/ theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hvAux⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hvAux⟩
/-- 证明条件 E.FamA g' w。 -/ theorem famAux_5 (E : FieldCharZeroCharZeroQuotData) {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.FamA g w) :
    E.FamA g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => algOfSize h (hw.2.2 l)⟩
/-- 证明整性。 -/ theorem isIntegralAux_5 {k K : Type} [Field k] [Field K] [Algebra k K] {S T : Subalgebra k K} {x : K}
    (hT : ∀ y ∈ T, IsIntegral S y) (hx : IsIntegral T x) : IsIntegral S x := by
  let M := integralClosure S K
  have symplecticGroupAux_18 : ∀ y ∈ T, y ∈ M := fun y hy => (mem_integralClosure_iff S K).2 (hT y hy)
  let φ : T →+* M :=
    { toFun := fun y => ⟨y, symplecticGroupAux_18 y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T M := φ.toAlgebra
  have : IsScalarTower T M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (A := M) x (hx.tower_top (A := M))
/-- 证明整性。 -/ theorem isIntegralAux_3 {k K : Type} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K}
    (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)
/-- 选取 r 等，使所列约束同时成立。 -/ theorem famGtAlgIndependent (E : FieldCharZeroCharZeroQuotData) {γ ι : Type} [Fintype γ] [Fintype ι] {c : γ → E.K} {z : ι → E.K} {g g' : ℕ}
    (hg : g ≤ g') (hz : E.FamA g z) (hi : AlgebraicIndependent (gen c) z) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamA g' (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hform : (fun k => ∑ i, ((if e k = i then 1 else 0 : ℤ) : E.K) * z i) = z ∘ e := by
    funext k
    simp
  refine ⟨Fintype.card ι, fun k i => if e k = i then 1 else 0, ?_, ?_, ?_⟩
  · rw [hform]
    refine ⟨hz.1.trans hg, ?_, fun k => algOfSize hg (hz.2.2 (e k))⟩
    simpa using hz.2.1.trans hg
  · rw [hform]
    exact hi.comp e e.injective
  · intro i
    rw [hform]
    exact isIntegralAux_3 (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)
end MonotoneFamCond
open MonotoneFamCond
/-- 证明条件 MonotoneFamCond。 -/ theorem stepHiter : MonotoneFamCond := by
  classical
  intro F hF hle E step g γ ι _ _ c z hc hz
  have hiterImpl : ∀ n b, b ≤ F^[n] b := fun n b => Function.id_le_iterate_of_id_le hle n b
  suffices key : ∀ (m g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), Fintype.card ι = m → E.FamA g c → E.FamA g z →
      ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamA (F^[m] g) (fun k => ∑ i, ℓ k i * z i) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
        ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) from
    key _ g ι z rfl hc hz
  intro m
  induction m with
  | zero =>
    intro g ι _ z hcard hc hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    exact famGtAlgIndependent E (hiterImpl 0 g) hz algebraicIndependent_empty_type
  | succ m ih =>
    intro g ι _ z hcard hc hz
    by_cases hi : AlgebraicIndependent (gen c) z
    · exact famGtAlgIndependent E (hiterImpl _ g) hz hi
    have hNeA : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := hNeA
    obtain ⟨n, hn, hj⟩ := step g γ ι c z j hc hz hi
    let z' : {i // i ≠ j} → E.K := fun i => z i - (n i : E.K) * z j
    have hcardA : Fintype.card {i // i ≠ j} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      simp
    have hc' : E.FamA (F g) c := famAux_5 E (hle g) hc
    have hz' : E.FamA (F g) z' :=
      ⟨hz.1.trans (hle g), (Fintype.card_subtype_le _).trans (hz.2.1.trans (hle g)), fun i => (hn i).2⟩
    obtain ⟨r, hMap_8, hfam, hind, hint⟩ := ih (F g) {i // i ≠ j} z' hcardA hc' hz'
    let ℓ : Fin r → ι → ℤ := fun k i =>
      if h : i = j then -∑ i' : {i // i ≠ j}, hMap_8 k i' * (n i' : ℤ) else hMap_8 k ⟨i, h⟩
    have hform : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ i, (hMap_8 k i : E.K) * z' i := by
      funext k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
      simp only [ℓ, z', ↓reduceDIte]
      have : ∀ i : {i // i ≠ j}, (if h : (i : ι) = j then -∑ i' : {i // i ≠ j}, hMap_8 k i' * (n i' : ℤ)
          else hMap_8 k ⟨i, h⟩) = hMap_8 k i := fun i => by simp [i.2]
      simp only [this]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      have e : ∑ x : {i // i ≠ j}, (hMap_8 k x : E.K) * ((n x : E.K) * z j) =
          (∑ x : {i // i ≠ j}, (hMap_8 k x : E.K) * (n x : E.K)) * z j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      ring
    refine ⟨r, ℓ, ?_, ?_, ?_⟩
    · rw [hform, Function.iterate_succ_apply]
      exact hfam
    · rw [hform]
      exact hind
    · rw [hform]
      set A := Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (hMap_8 k i : E.K) * z' i)
      have hMvPolyLeMax : IsIntegral A (z j) := by
        refine isIntegralAux_5 (T := Algebra.adjoin (gen c) (Set.range z')) ?_ hj
        intro y hy
        have hle' : Algebra.adjoin (gen c) (Set.range z') ≤ (integralClosure A E.K).restrictScalars (gen c) := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          exact (mem_integralClosure_iff A E.K).2 (hint i)
        exact (mem_integralClosure_iff A E.K).1 (hle' hy)
      intro i
      by_cases hij : i = j
      · subst hij
        exact hMvPolyLeMax
      · have hzi : z i = z' ⟨i, hij⟩ + (n i : E.K) * z j := by simp [z']
        rw [hzi]
        refine (hint ⟨i, hij⟩).add (IsIntegral.mul ?_ hMvPolyLeMax)
        simpa using isIntegral_algebraMap (R := A) (A := E.K) (x := (n i : A))
end Arithmetic.V.EffectiveForm.CardAbs
end
end

/- P.M68602 -/
section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
/-- 证明条件 CharZeroMvPolyCond_61。 -/ theorem pushNotAux_23 : CharZeroMvPolyCond_61 := by
  intro F σ _ _ _ P D hP hD
  classical
  by_contra h
  push Not at h
  refine hP (eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → F)) (fun i => ?_) (fun x hx => ?_))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans hD)
  · choose n hn hnx using fun i => Finset.mem_image.mp (hx i)
    have hx' : x = fun i => (n i : F) := funext fun i => (hnx i).symm
    subst hx'
    exact h n fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hn i))
end Arithmetic.V.EffectiveForm.CardAbs
end

/- P.M50812 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Height
/-- 给出 ∏ w : InfinitePlace K, G w ^ w.mult 的等价表达式。 -/ theorem infinitePlaceEq_4 {K : Type} [Field K] [NumberField K]
    (G : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, G w ^ w.mult = ∏ φ : K →+* ℂ, G (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => G (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => G w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]
/-- 化简左端为 0。 -/ theorem valueEqZero_355 {K : Type} [Field K] [NumberField K] (n : ℕ) : relativeLogHeight (0 : Fin n → K) = 0 := by
  have h : ∀ w : InfinitePlace K, infiniteNorm w (0 : Fin n → K) = 0 := fun w => by simp [infiniteNorm]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [relativeLogHeight, Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, zero_pow w.mult_ne_zero]),
    zero_mul]
/-- 证明 relativeLogHeight x = mulHeight x。 -/ theorem relativeLogHeightEqHeight_2 {K : Type} [Field K] [NumberField K] {n : ℕ} {x : Fin n → K}
    (hx : x ≠ 0) : relativeLogHeight x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
section Extension
variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
open scoped Classical in
/-- 化简左端为 Module.finrank F M。 -/ theorem univEqFinrank_2 (ψ : F →+* ℂ) :
    (Finset.univ.filter fun φ : M →+* ℂ => φ.comp (algebraMap F M) = ψ).card =
      Module.finrank F M := by
  classical
  let _ : Algebra F ℂ := ψ.toAlgebra
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  rw [← AlgHom.natCard_of_splits F M ℂ (fun _ => IsAlgClosed.splits _), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun φ =>
        { toRingHom := φ.1
          commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.mp φ.2).2 r }
      invFun := fun f => ⟨(f : M →+* ℂ), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        RingHom.ext fun r => f.commutes r⟩⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }
/-- 给出有限积的等价表达式。 -/ theorem infinitePlaceEq_7 {n : ℕ} (x : Fin n → F) :
    ∏ w : InfinitePlace M, infiniteNorm w (fun i => algebraMap F M (x i)) ^ w.mult =
      (∏ v : InfinitePlace F, infiniteNorm v x ^ v.mult) ^ Module.finrank F M := by
  classical
  rw [infinitePlaceEq_4, infinitePlaceEq_4, ← Finset.prod_pow]
  have hG : ∀ φ : M →+* ℂ, infiniteNorm (InfinitePlace.mk φ) (fun i => algebraMap F M (x i)) =
      infiniteNorm (InfinitePlace.mk (φ.comp (algebraMap F M))) x := fun φ => by
    simp only [infiniteNorm, InfinitePlace.apply, RingHom.comp_apply]
  simp_rw [hG]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : M →+* ℂ => φ.comp (algebraMap F M))
    (fun φ => infiniteNorm (InfinitePlace.mk (φ.comp (algebraMap F M))) x)]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => infiniteNorm (InfinitePlace.mk ψ) x)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert univEqFinrank_2 (M := M) ψ
/-- 给出有限积的等价表达式。 -/ theorem finitePlaceEq {n : ℕ} (y : Fin n → 𝓞 F) (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace M, ⨆ i, w (algebraMap F M (y i : F)) =
      (∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F)) ^ Module.finrank F M := by
  have hz : (fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) ≠ 0 := by
    intro h
    apply hy
    funext i
    exact RingOfIntegers.algebraMap.injective F M (by simpa using congr_fun h i)
  have hF := absNorm_mul_finprod_finitePlace_eq_one hy
  have hM := absNorm_mul_finprod_finitePlace_eq_one hz
  have hspanA : Ideal.span (Set.range fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 M)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hspanA, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M) M] at hM
  push_cast at hM
  have overAux_24 := eq_inv_of_mul_eq_one_right hF
  have hPowBound_76 := eq_inv_of_mul_eq_one_right hM
  rw [← inv_pow, ← overAux_24] at hPowBound_76
  exact hPowBound_76
/-- 化简左端为 mulHeight x ^ Module.finrank F M。 -/ theorem heightEq {n : ℕ} (x : Fin n → F) :
    mulHeight (fun i => algebraMap F M (x i)) = mulHeight x ^ Module.finrank F M := by
  classical
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, mulHeight_zero, mulHeight_zero, one_pow]
  have halg : ∀ a : F, IsAlgebraic ℤ a := fun a =>
    IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ a)
  set N : ℕ := ∏ i, Algebra.natDenominator (x i)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (halg (x i)).natDenominator_ne_zero
  have hint : ∀ i, IsIntegral ℤ (N • x i) := fun i =>
    Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let y : Fin n → 𝓞 F := fun i => ⟨N • x i, hint i⟩
  have hy : ∀ i, (y i : F) = (N : F) * x i := fun i => by
    simp [y, nsmul_eq_mul]
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNM : (N : M) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hyx : (fun i => (y i : F)) = (N : F) • x := funext fun i => by simp [hy i]
  have hMulVecEqZero : (fun i => algebraMap F M (y i : F)) = (N : M) • fun i => algebraMap F M (x i) :=
    funext fun i => by simp [hy i]
  have hy0 : (fun i => (y i : F)) ≠ 0 := by
    rw [hyx]
    exact smul_ne_zero hNF hx
  have toExt19 : (fun i => algebraMap F M (y i : F)) ≠ 0 := by
    rw [hMulVecEqZero]
    refine smul_ne_zero hNM fun h => hx (funext fun i => ?_)
    exact (algebraMap F M).injective (by simpa using congr_fun h i)
  have hyO : y ≠ 0 := fun h => hy0 (by rw [h]; rfl)
  rw [← mulHeight_smul_eq_mulHeight x hNF, ← hyx,
    ← mulHeight_smul_eq_mulHeight (fun i => algebraMap F M (x i)) hNM, ← hMulVecEqZero,
    NumberField.mulHeight_eq hy0, NumberField.mulHeight_eq toExt19, mul_pow,
    ← finitePlaceEq y hyO]
  congr 1
  exact infinitePlaceEq_7 (fun i => (y i : F))
/-- 证明两侧 relativeLogHeight 的值相同。 -/ theorem relativeLogHeightEq {n : ℕ} (x : Fin n → F) :
    relativeLogHeight (fun i => algebraMap F M (x i)) = relativeLogHeight x ^ Module.finrank F M := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, valueEqZero_355, valueEqZero_355, zero_pow Module.finrank_pos.ne']
  have hx' : (fun i => algebraMap F M (x i)) ≠ 0 := fun h =>
    hx (funext fun i => (algebraMap F M).injective (by simpa using congr_fun h i))
  rw [relativeLogHeightEqHeight_2 hx, relativeLogHeightEqHeight_2 hx', heightEq]
/-- 化简左端为 affHt x。 -/ theorem affineHeightEq_7 {n : ℕ} (x : Fin n → F) :
    affHt (fun i => algebraMap F M (x i)) = affHt x := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have hk : (0 : ℝ) < Module.finrank F M := Nat.cast_pos.mpr Module.finrank_pos
  rw [affHt, affHt, relativeLogHeightEq, Real.log_pow, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  rw [mul_comm (Module.finrank ℚ F : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'
end Extension
/-- 证明条件 NumFieldAffineHeightCond_4。 -/ theorem toAlgebraAux : NumFieldAffineHeightCond_4 := by
  intro F M _ _ _ _ ι n x
  let _ : Algebra F M := ι.toAlgebra
  exact affineHeightEq_7 (M := M) x
/-- 证明条件 NumFieldAffineHeightCond_6。 -/ theorem toAlgebraAux_2 : NumFieldAffineHeightCond_6 := fun M _ _ g n x =>
  toAlgebraAux M M (g : M →+* M) n x
end Arithmetic.Roth.Subspace
end
end

/- P.M46181 -/
section
noncomputable section
namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
open NumberField IsDedekindDomain Real Module AbcStatement Height
/-- 给出 Real.posLog (FinitePlace.mk v x) 的等价表达式。 -/ def NumFieldHeightOneSpectrum_49 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(vAdd v x : ℝ)) * logNorm v
/-- 以 logHeight₁ x 作为有限支撑和的上界。 -/ def NumFieldHeightOneSpectrum_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(vAdd v x : ℝ)) * logNorm v) ≤ logHeight₁ x
/-- 规定 vAdd v x⁻¹ = -vAdd v x。 -/ def NumFieldHeightOneSpectrum_52 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    vAdd v x⁻¹ = -vAdd v x
/-- 以 logHeight₁ x 作为有限支撑和的上界。 -/ def NumFieldHeightOneSpectrum_31 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (vAdd v x : ℝ) * logNorm v) ≤ logHeight₁ x
/-- 给出 logHeight₁ (n : F) 的等价表达式。 -/ def NumFieldLogHeightCond_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n
/-- 限制 logHeight₁ (x - 1) 的上界。 -/ def NumFieldLogHeightCond_23 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2
/-- 规定集合的有限性。 -/ def NumFieldHeightOneSpectrum_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | vAdd v x ≠ 0}.Finite
/-- 限制 logarithmicRadical x 的上界。 -/ def NumFieldLogarithmicRadical_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      logarithmicRadical x ≤ heightOneSpectrumMaxVal a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (vAdd v x : ℝ) * logNorm v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (vAdd v (x - 1) : ℝ) * logNorm v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(vAdd v x : ℝ)) * logNorm v)) / finrank ℚ F
/-- 规定条件 NumFieldFinrankCond_184。 -/ def ArithCond_682 : Prop :=
  NumFieldHeightOneSpectrum_28 → NumFieldHeightOneSpectrum_31 → NumFieldLogHeightCond_23 → NumFieldLogarithmicRadical_4 → SharpInequalityAtCond → NumFieldFinrankCond_184
/-- 规定条件 NumFieldFinrankCond_180。 -/ def UniformCond_20 : Prop :=
  NumFieldHeightOneSpectrum_28 → NumFieldHeightOneSpectrum_31 → NumFieldLogHeightCond_23 → NumFieldLogarithmicRadical_4 → Uniform → NumFieldFinrankCond_180
end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
end
end

/- P.M52396 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves
open NumberField Height IsDedekindDomain Real Module Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
/-- 规定所列各项对数高度条件。 -/ def NumFieldAevalEqCond_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), InjectiveAevalEqCond ρ → aevalEq_39 ρ x ≠ 0 →
    logHeight₁ x ≤ logHeightAevalEq ρ x + finrank ℚ L * log 2 ∧
      logHeightAux_4 ρ ≤ 3 * (k + 1) * (logHeightAevalEq ρ x + finrank ℚ L * log 2)
/-- 规定给定的商界。 -/ def NumFieldHeightOneSpectrum_71 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), InjectiveAevalEqCond ρ → aevalEq_39 ρ x ≠ 0 → aevalEq_39 ρ x₀ ≠ 0 →
    z ^ N * aevalEq_39 ρ x₀ = aevalEq_39 ρ x → v ∉ heightOneSpectrum_7 ρ → v ∉ heightOneSpectrum_9 ρ x₀ → v ∈ heightOneSpectrum_9 ρ x →
    ∀ m : ℤ, (∀ a, m ≤ vAdd v (x - aevalEq_13 ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        vAdd v (aevalEqUniv ρ x) - ((k + 3).choose 2 : ℤ) * m
/-- 估计有限支撑和的上界。 -/ def NumFieldHeightOneSpectrum_94 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), InjectiveAevalEqCond ρ → aevalEq_39 ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ vAdd v (x - aevalEq_13 ρ a)⁻¹) →
      (w v : ℤ) ≤ vAdd v (aevalEqUniv ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * logNorm v ≤
      ((k + 3).choose 2 : ℝ) * logHeightAevalEq ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)
/-- 规定给定的素位界。 -/ def NumFieldAevalEqCond : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), InjectiveAevalEqCond ρ →
    aevalEq_39 ρ x ≠ 0 → aevalEq_39 ρ x₀ ≠ 0 → z ^ N * aevalEq_39 ρ x₀ = aevalEq_39 ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * normFinrank_2 (heightOneSpectrum_9 ρ x \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * logHeightAevalEq ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)
/-- 规定条件 NumFieldAevalEqCond。 -/ def ArithCond_412 : Prop := NumFieldHeightOneSpectrum_71 → NumFieldHeightOneSpectrum_94 → NumFieldAevalEqCond
/-- 以 2 * logHeight₁ y 作为左端的上界。 -/ def NumFieldHeightOneSpectrum_121 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), normFinrank_2 {v : HeightOneSpectrum (𝓞 L) | vAdd v y ≠ 0} ≤
    2 * logHeight₁ y
/-- 规定条件 NumFieldHeightOneSpectrum_121。 -/ def ArithCond_645 : Prop := NumFieldHeightOneSpectrum_31 → NumFieldHeightOneSpectrum_28 → NumFieldHeightOneSpectrum_16 → NumFieldHeightOneSpectrum_121
/-- 要求存在满足条件的实数 c。 -/ def NumFieldAevalEqCond_3 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), InjectiveAevalEqCond ρ →
    aevalEq_39 ρ x ≠ 0 → aevalEq_39 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      normFinrank_2 (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀) ≤ c * (logHeightAevalEq ρ x + finrank ℚ L)
/-- 规定条件 NumFieldAevalEqCond_3。 -/ def ArithCond_647 : Prop := NumFieldAevalEqCond_2 → NumFieldHeightOneSpectrum_121 → NumFieldHeightOneSpectrum_16 → NumFieldAevalEqCond_3
end Arithmetic.SuperellipticCurves
end
end

/- P.M40686 -/
section
namespace Arithmetic.SuperellipticCurves.ExplicitInequalities
/-- 给出幂的计算规则。 -/ def arithmeticExplicitInequalities_49 (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)
/-- 取值为 N * (k + 2).choose 2。 -/ def arithmeticExplicitInequalities_53 (N k : ℕ) : ℕ := N * (k + 2).choose 2
/-- 给出积的计算规则。 -/ def arithmeticExplicitInequalities_46 (N k : ℕ) : ℕ := 3 * (3 * k + 4) * arithmeticExplicitInequalities_53 N k
/-- 给出积的计算规则。 -/ def arithmeticExplicitInequalities_44 (N k K : ℕ) : ℕ := 3 * arithmeticExplicitInequalities_53 N k * (arithmeticExplicitInequalities_49 k + K * (3 * k + 4))
/-- 给出积的计算规则。 -/ def arithmeticExplicitInequalities_34 (N k e K C : ℕ) : ℕ :=
  3 * arithmeticExplicitInequalities_53 N k * (arithmeticExplicitInequalities_49 k * e + 2 * (arithmeticExplicitInequalities_44 N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e
noncomputable section
open NumberField Height IsDedekindDomain Real Module Arithmetic.SuperellipticCurves
/-- 规定给定的素位界。 -/ def NumFieldAevalEqCond_5 : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), InjectiveAevalEqCond ρ →
    aevalEq_39 ρ x ≠ 0 → aevalEq_39 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      normFinrank_2 (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀) ≤ arithmeticExplicitInequalities_49 k * (logHeightAevalEq ρ x + finrank ℚ L)
/-- 限制 logHeight₁ (x 0) 的上界。 -/ def HyperbolicNumFieldCond_2 : Prop :=
  ∀ N k e K C : ℕ, Hyperbolic N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, InjectiveAevalEqCond ρ → ∀ (x₀ : L) (x : Fin (arithmeticExplicitInequalities_44 N k K + 1) → L), aevalEq_39 ρ x₀ ≠ 0 →
      (∀ i, aevalEq_39 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * aevalEq_39 ρ x₀ = aevalEq_39 ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + logHeightAux_4 ρ + e)) →
      ∑ i, logHeightAevalEq ρ (x i) ≤ normFinrank_2 (heightOneSpectrum_7 ρ ∪ ⋃ i, heightOneSpectrum_9 ρ (x i)) +
          1 / ((arithmeticExplicitInequalities_46 N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + logHeightAux_4 ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ arithmeticExplicitInequalities_34 N k e K C
/-- 规定条件 HyperbolicNumFieldCond_2。 -/ def ArithExplicitInequalities_20 : Prop := NumFieldAevalEqCond_5 → HyperbolicNumFieldCond_2
end
end Arithmetic.SuperellipticCurves.ExplicitInequalities
end

end
