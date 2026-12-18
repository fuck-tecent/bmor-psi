import Conjectures.Goldbach.AlreadFieldsDiscriminant.RankDimensionComparison3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc4
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldAtomBounds3

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M39091 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 用归纳法证明幂恒等式。 -/
theorem powEqFinsupp_2 {σ : Type} (c : σ → ℕ) (a : ProjH (fun _ : σ => n)) :
    idlEqP p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : inrE (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    simp only [idlEqP, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [idlEqP, Finsupp.weight_single, natBd, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
/-- 改写后证明属于smDep。 -/
theorem qMemSubmDep_14 {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : psIdl K (fun _ : σ => n)}
    (h : Q ∈ (WVD.mvP14 K fun v : inrE (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ smDep p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [WVD.finsupp2] at h1
  have h2 : ((Finsupp.weight (fun v : inrE (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), powEqFinsupp_2]
  exact mul_le_mul_of_nonneg_right h2 hp.le
/-- 用归纳法证明乘积恒等式。 -/
theorem finsuppEq_44 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring
/-- 用归纳法证明Finsupp.weight为零。 -/
theorem finsuppEqZero_4 {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]
/-- 用归纳法证明Finsupp.weight恒等式。 -/
theorem finsuppEq_61 {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp
variable {ι φ : Type} {s : ℕ}
/-- 定义inrAux_21的取值规则。 -/
def inrAux_21 : ArithCarrier ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem wittVectorCastRingHom (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WVD.AnalyticAtH (p := p) (WVD.mvP14 K u) 0 m (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* psIdl K (fun _ : ArithCarrier ι φ s => n))]
  exact WVD.mvPMem u _
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem aevalEqGtInl (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem wittVector_89 (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(evalIff5, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittVector_26, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
/-- 由整数约束推出WVD.AnalyticAtH。 -/
theorem wittVectorUnfold (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (kkA m : ℕ)
    (hν : WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    WVD.AnalyticAtH (WVD.mvP14 K u) (((n : ℤ) - 1) * γ) m (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA) := by
  unfold wittVector_5
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((wittVectorCastRingHom u m _).mul (hν.pow i)).ofeqA (zero_add _)).mono (WVD.monotoneMvP u)
    (mul_le_mul_of_nonneg_right hi' hγ)
/-- 由hx.mul推出属于WVD.mvP14。 -/
theorem aevalEqInl_8 (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (integerAux_31 : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (kkA j : ℕ) (hx : WVD.AnalyticAtH (WVD.mvP14 K u) integerAux_31 j (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)))
    (hν : WVD.AnalyticAtH (WVD.mvP14 K u) γ j (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n kkA).coeff j ∈
      (WVD.mvP14 K u).F ((integerAux_31 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (wittVectorUnfold u hγ kkA j hν)) j le_rfl
/-- 由定义得aevalEqInl_3恒等式。 -/
theorem aevalElimInr_2 (k : ℕ) (τ : ι → ℝ) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ = aeval fun v : inrE (fun _ : ι => n) =>
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) * wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff
          v.1.2 := rfl
/-- 由aeval_X推出aevalEqInl_3恒等式。 -/
theorem elimInrAevalEq (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : inrE (fun _ : ι => n))) =
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n (zilberHeights n k τ l)).coeff j :=
  aeval_X _ _
/-- 改写后证明属于WVD.mvP14。 -/
theorem monomialFinsupp (k : ℕ) (τ : ι → ℝ) (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ)
    (G : inrE (fun _ : ι => n) → ℤ)
    (hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F (G v))
    (a : ProjH (fun _ : ι => n)) (c : K) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (WVD.mvP14 K u).F (Finsupp.weight G a) := by
  rw [aevalElimInr_2]
  have hC : ∀ c : K, algebraMap K (psIdl K (fun _ : ArithCarrier ι φ s => n)) c ∈ (WVD.mvP14 K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem u c
  exact WVD.MulSubgroups.mvPLeSupp (WVD.mvP14 K u) (WVD.monotoneMvP u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])
/-- 改写后证明属于WVD.mvP14。 -/
theorem asSumMapSum_2 (k : ℕ) (τ : ι → ℝ) (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(evalIff5, j), hj.2⟩ ≤ 0) (P : psIdl K (fun _ : ι => n)) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ (WVD.mvP14 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F ((fun _ => 0) v) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by simp))
      (aevalEqInl_8 u 0 le_rfl v.1.1 _ v.1.2
        (aevalEqGtInl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (wittVector_89 u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := monomialFinsupp k τ u _ hG a (P.coeff a)
  rwa [finsuppEqZero_4] at h
/-- 整理多项式得属于smDep。 -/
theorem monomialSubmDep (k : ℕ) (τ : ι → ℝ) (padicIntDistinct : ArithCarrier ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, padicIntDistinct (Sum.inl l) ≤ c l) (hg : padicIntDistinct evalIff5 ≤ g) (a : ProjH (fun _ : ι => n)) (c₀ : K) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ smDep p _ K (fun l => (padicIntDistinct l : ℝ))
      (idlEqP p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * idlEqP p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ := fun v => ((padicIntDistinct v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F
        ((fun v : inrE (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by push_cast; ring))
      (aevalEqInl_8 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (aevalEqGtInl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (wittVector_89 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := qMemSubmDep_14 padicIntDistinct (monomialFinsupp k τ u _ hG a c₀)
  rw [finsuppEq_44, WVD.finsupp2, WVD.finsupp2] at h
  refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans (le_of_eq ?_)
  have subalgebraAux_29 := powEqFinsupp_2 (p := p) c a
  have AevalCond_6 := powEqFinsupp_2 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -subalgebraAux_29 - ((n : ℝ) - 1) * AevalCond_6
/-- 由整数约束推出系数为一。 -/
theorem wittVector_79 (hn : 0 < n) (kkA : ℕ) :
    (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff 0 = 1 := by
  let c₀ : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) →+* psIdl K (fun _ : ArithCarrier ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (wittVector_26 p K n) = 0 := by simp [c₀, wittVector_26]
  have e : (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff 0 = c₀ (wittVector_5 p K n kkA) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, wittVector_5, map_sum, Finset.sum_range_succ']
  simp [hν]
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqElimInr_6 {σ : Type} (hn : 0 < n) (l : σ) :
    (aevalId p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : inrE (fun _ : σ => n)) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos hn
/-- 改写后证明aevalEqInl_3恒等式。 -/
theorem grpOverRename_2 (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (aevalEqInl_3 (s := s) (φ := φ) p K n k τ).comp (grpOver p (fun _ : ι => n) K) =
      (grpOver p (fun _ : ArithCarrier ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : aevalEqInl_3 (s := s) (φ := φ) p K n k τ ((aevalId p (fun _ : ι => n) K l).coeff 0) =
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (aevalEqEqElimInr_6 hn l)).trans (elimInrAevalEq k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, wittVector_79 hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow, e]
end
open Classical in
/-- 由线性关系推出该结论。 -/
theorem castPosOut : PrimeRestrictSupportCond := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = tendstoAtTop n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := WVD.mvPIffSupp.1 h b hb
    rw [finsuppEq_61] at h1
    show b (tendstoAtTop n hn) = 0
    omega
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((inrAux_21 (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [inrAux_21])
      (fun j hj => by simp [inrAux_21, evalIff5]) P
    have h' := qMemSubmDep_14 inrAux_21 h
    have hω : ∀ l, algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) l ≤ (inrAux_21 l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [algebraicIndependent_2, inrAux_21]
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans
        ((depIffSupp.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, inlInr_3 (ι := ι) (φ := φ) (s := s) n k τ l ≤ (inlInr_14 n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [inlInr_3, inlInr_14]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ smDep p _ K
        (fun l => (inlInr_14 n k τ l : ℝ))
        (idlEqP p (fun l => (zilberHeights n k τ l : ℝ)) a + ((n : ℝ) - 1) * idlEqP p 1 a) := by
      have := monomialSubmDep (s := s) (φ := φ) (p := p) (K := K) k τ (inlInr_14 n k τ)
          (zilberHeights n k τ) 1
        (fun l => le_rfl) (by simp [inlInr_14, evalIff5]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans ((depIffSupp.1 h b hb).trans ?_)
    exact add_le_add (depIffSupp.1 he a ha) (mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ smDep p _ K 1
        (idlEqP p 1 a + ((n : ℝ) - 1) * idlEqP p 1 a) := by
      have := monomialSubmDep (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans ?_
    calc idlEqP p 1 a + ((n : ℝ) - 1) * idlEqP p 1 a = n * idlEqP p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (grpOverRename_2 hn k τ) _
end Arithmetic.E.IsPoslyHomog
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
namespace IsWeightedHomogeneousOneWeighted
section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)
/-- 用幂运算定义inlInr_46。 -/
def inlInr_46 (v : inrE (fun _ : ArithCarrier ι φ s => n)) : ℤ := ((inlInr_14 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
/-- 由inlInr_46构造dep18。 -/
def dep18 : WVD.MulSubgroups (psIdl K (fun _ : ArithCarrier ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (inlInr_46 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : psIdl K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqDep_3 (a : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    Finsupp.weight (inlInr_46 p n k τ) a = (dep3 p n k τ a : ℤ) := by
  rw [dep3, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [inlInr_46]
/-- 改写后证明属于submAux_111。 -/
theorem fMemSubm {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} {N : ℕ}
    (h : F ∈ (dep18 p K n k τ).F N) : F ∈ submAux_111 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [submAux_111, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsuppEqDep_3] at h'
  exact_mod_cast h'
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem depAevalEq (l : ArithCarrier ι φ s) (m : ℕ) :
    WVD.AnalyticAtH (dep18 p K n k τ) (inlInr_14 n k τ l) m (aevalId p (fun _ : ArithCarrier ι φ s => n) K l) := by
  intro j _
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (inlInr_46 p n k τ) (⟨(l, j), h⟩ : inrE (fun _ : ArithCarrier ι φ s =>
      n)) using 1
    simp [inlInr_46]
  · exact zero_mem _
/-- 由整数约束推出和式恒等式。 -/
theorem finsuppWeight_9 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (zilberHeights n k τ) a ≤ E) :
    Finsupp.weight (inlInr_14 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s)
          (E - Finsupp.weight (zilberHeights n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • zilberHeights n k τ l) + (E - Finsupp.weight (zilberHeights n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega
/-- 改写后证明属于S.support。 -/
theorem supportEqFinsupp_2 (S : ArithCarrier ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (inlInr_14 n k τ v : ℤ) = (Finsupp.weight (inlInr_14 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end
section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ}
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem finsuppGtPow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WVD.AnalyticAtH Φ (γ v) m (f v)) :
    WVD.AnalyticAtH Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WVD.AnalyticAtH.ackMem
  | insert v t hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end
end IsWeightedHomogeneousOneWeighted
end Arithmetic.E.IsPoslyHomog
end
end
end

/- P.M82468 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators
open APF APF.Ultralimits RMA
variable {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 汇集g、one等数据。 -/
structure SeparatedFamily (Z : σ → sm16) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  g : Fin k → APF.Ultralimits.sgEquiv
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, saMvP (submAux_21 (g v) Z) (sm42 Z α γ 1 (N v)) π'
  E : AGG.SuppDeg A k
  exIsFac : ∀ v, E.exIsFac v = PrimesMass.exMvIdeal (N v)
  lab : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
namespace SeparatedFamily
variable {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : SeparatedFamily Z α γ y ρ k N H π')
/-- 取fiber为F.E.rHBd (atTopElim s)。 -/
def fiber (s : ℤ × ℤ) : A.M.F := F.E.rHBd (atTopElim s)
/-- 要求IsCoprime等条件同时成立。 -/
def SrLam (_F : SeparatedFamily Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
/-- 取对数定义suppLeUniv。 -/
def suppLeUniv (_F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end SeparatedFamily
end Arithmetic.E.PminBigOperators
end
end

/- P.M56630 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators
open APF APF.Ultralimits RMA Arithmetic.E.InlH
/-- 要求Nonempty。 -/
def SubmInjectiveCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    LocMes Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFinGenerated y →
        BinFm.IntStep y ρ →
    Nonempty (SeparatedFamily Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))
/-- 要求F.E.saMvP。 -/
def SubmCond_14 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') (s : ℤ × ℤ), F.SrLam s → F.E.saMvP (atTopElim s)
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def SubmSupportMonomialCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ),
    A.IsFinGenerated y → F.SrLam s → A.IsFinGenerated (F.fiber s) ∧ BinFm.IntStep (F.fiber s) (k * ρ) ∧ (F.fiber s).mom1 =
        k * y.mom1 ∧
      d.D (F.fiber s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s
/-- 要求radius恒等式。 -/
def SubmCond_18 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.SrLam s → F.SrLam s' →
        radius (F.fiber s).negShift = radius (F.fiber s').negShift
/-- 要求乘积的上界。 -/
def SubmLocCond_3 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y → SmBd S Z a y e p m →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧
        2 * H < S.pmin → F.SrLam s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T
    SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', GradedFam S Z (p - π') m'' → m' + m'' < S.W.card →
        k * valLtOne S a 0 ^ 2 - μ - δ * valLtOne S a 0 ≤ radius (F.fiber s).negShift * valLtOne S a 0 ∧ radius (F.fiber s).negShift ≤
            k * valLtOne S a 0 + δ
/-- 要求幂的上界。 -/
def NumberFieldFinrankCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → MSS → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    SmOnePt ζ κ κ₁ l → Ar5 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → LocU (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω)
        a) ≤ e₀) →
    dist x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (N v : ZMod p)) u
        (oneCl ((s₁ : ZMod p) / s₂))) ≤ b →
    let EsCore := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := radius (ζ E a)
    let δ := k * e₀ + b
    let μ := eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ cPair x (ζ EsCore a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ EsCore a) ≤ δ / k + √(2 * μ / k) ∧
      radius x ≤ k * r + δ
/-- 要求S.EvalGtNcard等条件同时成立。 -/
def SubmPminCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ) (T : ℝ),
    F.SrLam s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.EvalGtNcard (4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.reduceFil P (F.fiber s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)
/-- 要求所需的τ₀存在。 -/
def SubmPrimesCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n),
    A.IsFinGenerated y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.suppLeUniv S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.fiber (0, 1)))
            ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (radius (F.fiber (0, 1)).negShift / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)
/-- 要求乘积非负。 -/
def ArithCond_65 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → SubMem a a' →
    0 ≤ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ∧ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ≤ n * κ
/-- 要求幂为正。 -/
def SubmContainsSpecialLinear : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PowSqLe S b J t → ContainsSpecialLinearCore n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y →
            SmBd S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.SrLam s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fiber s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5)
/-- 要求两项条件等条件同时成立。 -/
def SubmCondCond : Prop := NumberFieldFinrankCond_14 ∧ SubmPminCond ∧ SubmInjectiveCond ∧ SubmCond_14 ∧ SubmSupportMonomialCond ∧ SubmCond_18 ∧ SubmLocCond_3 ∧
    SubmPrimesCond ∧ ArithCond_65
/-- 要求该结论。 -/
def ArithCond_74 : Prop := SubmContainsSpecialLinear
end Arithmetic.E.PminBigOperators
end
end

/- P.M64616 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.HtsPmin
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 整理多项式得幂恒等式。 -/
theorem powEq_259 {J : ℝ} (hJA : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) =
    (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]; congr 1; ring
/-- 由hB推出SmBd。 -/
theorem unfoldMulLeMulOfNonnegRight {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : PrimesPmin d n)
    {Z : σ → sm16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : SmBd S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : SmBd S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (hq P hP logHt8 E hE).trans he⟩
/-- 由多项式不等式推出F.suppLeUniv的上界。 -/
theorem sEval {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : PowSqLe S b J t) (hB : ContainsSpecialLinearCore n b C S.c₀ J t) (hClosedBallMembership : 0 ≤ X) (algebraicClosureAux_18 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (hk0Aux : 0 < k) (realAux_48 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (htsAux : ht s ≤ J ^ (3 / 2 : ℝ))
    (hENNRealGt : eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.fiber s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k +
            √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.hLamNonneg k (∑ x, (a x : ℝ))) / k)) (p - π')
              (m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T)) :
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fiber s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5) := by
  have hByEq_5 : (20 : ℝ) ≤ J := hB.powBd9
  have hJ0Aux : (0 : ℝ) ≤ J := by linarith
  have hLog12 : (20 : ℝ) ≤ t := by
    have h1 := hB.hLe_6.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have ht0Aux : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with starProjectionAux
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJ0Aux _
  have hpowA : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => powEq_259 hJ0Aux j
  have formallyUnramifiedAux_5 : J = u ^ 20 := by rw [← hpowA 20]; norm_num
  have hLogEqLogLeSubOneOfPos : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← hpowA 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hpowA 30]; norm_num
  have hPowEq_382 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← hpowA 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [formallyUnramifiedAux_5]; ring
  have isCM4 : J ^ 5 = u ^ 100 := by rw [formallyUnramifiedAux_5]; ring
  have hValueNeZero_34 : J ^ 10 = u ^ 200 := by rw [formallyUnramifiedAux_5]; ring
  have hbig : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← formallyUnramifiedAux_5]; exact hB.hPowLeJ_3
  have htbAux : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := hbig
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.hBBd2
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
        _ ≤ u ^ 20 := hbig
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have httAux : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ ht1Aux hj).trans htu
  have hLeAddSelfEq : (20 : ℝ) ≤ u := by
    have := httAux 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hIdealGtElim : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hUnderEq : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ hClosedBallMembership algebraicClosureAux_18 j
  have hMatrixEq_3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have kAux : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have hH0 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := realAux_48.trans ((hUnderEq 9).trans (httAux 9 (by norm_num)))
  have valuationAeval : (H : ℝ) ≤ u := hH.trans ((hUnderEq 10).trans (httAux 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((hUnderEq 3).trans (httAux 3 (by norm_num)))
  have sqrtAux_22 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (realAux_48.trans (hUnderEq 9)) (hρ.trans (hUnderEq (b + 16))) kAux (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ u ^ 2 := htbAux
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have hValueNonneg_53 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) hValueNonneg_53)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤
        u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact httAux 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have hAddBound_22 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans hLogEqLogLeSubOneOfPos.le) hMatrixEq_3
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have hCardEq_17 : F.suppLeUniv S ≤ u ^ 30 := by
    unfold SeparatedFamily.suppLeUniv
    have a1 := hIdealGtElim 26 29 (by norm_num)
    have a2 := hIdealGtElim 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have coeff52 : F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ hCardEq_17
  have hts' : ht s ≤ u ^ 30 := h32 ▸ htsAux
  have hSLeUniv : d.D (F.fiber s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 :=
            mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := hIdealGtElim 30 39 (by norm_num)
    have a2 := hIdealGtElim 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMulEq_55 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [hPowEq_382]; push_cast; exact sqrtAux_22
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right hLeAddSelfEq hu0
    have h2 := hIdealGtElim 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have hpmAux : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← hValueNeZero_34]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨coeff52, hSLeUniv, hMulEq_55, unfoldMulLeMulOfNonnegRight S hR ?_ ?_⟩
  ·
    have hkAux : (0 : ℝ) < k := Nat.cast_pos.mpr hk0Aux
    have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0Aux
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := hIdealGtElim 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ hkAux]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, hk1Aux]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.zilberHeights
    obtain ⟨-, hcb⟩ := hN.hLamNonneg k (∑ x, (a x : ℝ))
        (hku.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg)
          (hau.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have hn0Aux : (0 : ℝ) ≤ n := n.cast_nonneg
    have hltCore : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg hn0Aux hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [hLog12]
    have hc2Core : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hκκ'.trans hκ') hn0Aux
    have hμ : 2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k
        (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [hENNRealGt, hcb, hc1, hc2Core, hltCore]
    have hsq : √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.hLamNonneg k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity),
                                     Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [isCM4]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.suppLeUniv S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.suppLeUniv S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have diffExp : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := hIdealGtElim 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', diffExp, valuationAeval]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤
            2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := hIdealGtElim 72 99 (by norm_num)
    have a2 := hIdealGtElim 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hLeAddSelfEq]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]
end Arithmetic.E.PminBigOperators.WinWt.HtsPmin
end
end

/- P.M96003 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.CoeIntIsUnitIffIsCoprimePrimeIff
open APF APF.Ultralimits RMA APF.ResGeo APF.Ultralimits.PrimesMass APF.Ultralimits.IdxDiscrete
  Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 分情形证明LocU。 -/
theorem updateGt {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) {α γ : σ} (hNeA : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    LocU fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (cardEqSubtype (poly8 α γ b c) (surjPoly hNeA hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [poly8]
  · simp [poly8, hδ]
/-- 由线性关系推出该结论。 -/
theorem dsimpZMod : NumberFieldFinrankCond_14 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNeA hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [zMod37 hn] using hN) isUnit
    (by rw [zMod37 hn, zMod37 hn, div_mul_cancel₀ _ hp])
  simp only [zMod37 hn] at bound
  have hinj : Function.Injective fun v => oneCl (((N v : ℤ) : ZMod p)) := injGtMod.comp hN
  have hSizeNonneg : ∀ v, LocU fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using updateGt hE hNeA isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := updateGt hE hNeA isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have hZMod_11 := sqEqNonnegEq2 hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := oneCl (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (((N v : ℤ) : ZMod p))) z s with hh
  have evalBd := distBd22 p hinj u z s
  have normLeMul := distBd22 p hinj z z s
  have hAddBd20 : RMA.radius h ≤ k * RMA.radius (ζ E a) := normLeMul.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 hζ (hSizeNonneg v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have opTgt : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (evalE7 (K := AlgebraicClosure (ZMod p)) p
        (fun v => oneCl (((N v : ℤ) : ZMod p))) u s) h
    linarith [evalBd.1]
  have cPair : k * RMA.radius (ζ E a) ^ 2 -
      (eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e) ≤
      RMA.cPair h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have notBallCountable := powLeMat10 hk hAddBd20 hZMod_11 cPair opTgt
  refine ⟨notBallCountable.1, notBallCountable.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : RMA.radius h = dist h 0 := rfl
  linarith
end Arithmetic.E.PminBigOperators.WinWt.CoeIntIsUnitIffIsCoprimePrimeIff
end
end

/- P.M01980 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperators.WinWt.CoeSumSumFilter
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 用外延性验证属于Finset.range。 -/
theorem inrLeMul (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, subMemL a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold Ultralimits.subMemL
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring
/-- 整理多项式得eNNRealLeMetric恒等式。 -/
theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    eNNRealLeMetric n κ a = κ * ∑ l ∈ Finset.range n, (subMemL a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (inrLeMul n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, Ultralimits.eNNRealLeMetric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
/-- 由线性关系推出ArithCond_65。 -/
theorem mulSubSumSubDistrib : ArithCond_65 := by
  intro n κ a a' hκ ilCore
  simp only [matEqRange]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (subMemL a l : ℝ) - subMemL a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (ilCore l).1)
  have h1 : ∀ l ∈ Finset.range n, (subMemL a l : ℝ) - subMemL a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (ilCore l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((subMemL a l : ℝ) - subMemL a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith
/-- 由线性关系推出该结论。 -/
theorem offData (hoff : SubmCond_14) : SubmSupportMonomialCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.saMvP (atTopElim s) := hoff F s hs
  have dEqAdd : F.E.sumR = k * ρ := by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨AGG.imSubset F.E.toData F.E.fin (atTopElim s), ?_, ?_, ?_⟩
  · have h := IsCoprimeInt.oneInfty F.E off
    rw [dEqAdd] at h
    exact h
  · show (F.E.rHBd (atTopElim s)).mom1 = k * y.mom1
    rw [IsCoprimeInt.sum3 F.E off]
    have e : ∀ v, (F.E.z v).mom1 = y.mom1 := fun v => by
      rw [F.lab v]
      exact GsGeo.sgMatEq A.toGsGeo (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.clsA F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.actAbsEq (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dEqAdd,
        F.diteEqLeftConstEq] at h
    show d.D (F.E.rHBd (atTopElim s)) ≤ _
    unfold SeparatedFamily.suppLeUniv
    push_cast at h ⊢
    linarith
end Arithmetic.E.PminBigOperators.WinWt.CoeSumSumFilter
end

/- P.M74246 -/
/- 以矩阵记录坐标依赖，控制代换产生的变化。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 汇集var、leAddRightGood等数据。 -/
structure VarRepInlCondLiouvilleData : Prop where
  var : SubmCondZSubm
  leAddRightGood : MaxCondCardCondCond
  rep : InlH.HeightTransferSubmCond
  arithArithFilter : InlH.ArithInlCondCond_2
  fib : PminBigOperators.SubmCondCond
  arithAux_71 : PminBigOperators.ArithCond_74
  steps : BoundCond.LieSubringCond_2
  cardBd : UnivFilterH.SubmCondCond_2
  exact : ValMvP.PostCarrier
  unifEqRoot : AtomRulesTh.ArithOrderReductionHypotheses_2
end Arithmetic.E.UFRep
end
end

/- P.M20422 -/
/- 以矩阵记录坐标依赖，控制代换产生的变化。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 逐点验证乘积恒等式。 -/
theorem locEq_19 {Γ : Type} (g h : APF.Ultralimits.sgEquiv) (X : MSS → Γ) : moveVar (g * h * g⁻¹) (moveVar g X) =
    moveVar g (moveVar h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
end Arithmetic.E.UFRep
end
end

/- P.M19687 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 由整数约束推出T.n的上界。 -/
theorem powBoundAux_74 {T : FinRules} {s : PPM.UFRep} {m : ℕ} (hyp : AtomRulesTh.OrderHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have maxLeMaxRightMap : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩
end Arithmetic.E.UFRep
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

/- P.M64945 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
/-- 要求该结论。 -/
def ArithCond_106 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmSubgroupEquivCond_4
/-- 要求该结论。 -/
def ArithCond_113 : Prop := SubmCondZSubm → MaxCondCardCondCond → MetricSpaceMulActionCond
/-- 要求该结论。 -/
def ArithCond_85 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubgroupEquivDisjointCond
/-- 要求该结论。 -/
def ArithCond_108 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmSubgroupEquivCond_4 → MetricSpaceMulActionCond → SubgroupEquivDisjointCond →
    SubgroupEquivCardCond
/-- 要求ArithCond_81。 -/
def SubmCondCond_15 : Prop := SubmCondZSubm → MaxCondCardCondCond → ArithCond_81
/-- 要求SubgroupEquivCond。 -/
def SubmCondCond_16 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubgroupEquivCardCond → SubgroupEquivCond
/-- 要求NeZeroSubmCond_3。 -/
def SubmCondCond_23 : Prop := SubmCondZSubm → MaxCondCardCondCond → NeZeroSubmCond_3
/-- 要求该结论。 -/
def SubmCondCond_21 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmSubgroupEquivCond_7
/-- 要求SubmPrimesCond_5。 -/
def SubmCondCond_7 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmPrimesCond_5
/-- 要求SubmCond_42。 -/
def SubmCondCond_8 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_42
/-- 要求SubmCond_26。 -/
def SubmCondCond_11 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_26
/-- 要求SubmDistCond。 -/
def SubmCondCond_12 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmDistCond
/-- 要求SubmCond_24。 -/
def SubmCondCond_27 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_24
/-- 要求该结论。 -/
def ArithCond_92 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmLipschitzWithCond
end Arithmetic.E.UnivFilterH
end

/- P.M34584 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem negAddRevEq_3 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由hx推出DependsOn。 -/
theorem dependsOnAux_10 {Γ : Type} {E : MSS → Γ} {J J' : Finset MAI} (h : DependsOn E (J : Set MAI))
    (hJA : J ⊆ J') :
    DependsOn E (J' : Set MAI) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hJA (Finset.mem_coe.1 hi)))
/-- 用归纳法证明所需的N存在。 -/
theorem val6 {ι : Type} (W : Finset ι) (q : ι → Finset MAI → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset MAI, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hJA⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hJA
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)
/-- 由多项式不等式推出乘积的上界。 -/
theorem xLeSqrt_3 {X r D δ : ℝ} (hClosedBallMembership : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have hAddNeZero : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) hAddNeZero 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hClosedBallMembership hB two_ne_zero).1 hsq
/-- 由线性关系推出幂恒等式。 -/
theorem powEqDist {A : AGG} (g : APF.Ultralimits.sgEquiv) (y : A.M.F) :
    radius ((APF.RMA.box (y) (g • y))).negShift ^ 2 = 4 * radius y.negShift ^ 2 - dist y (g • y) ^ 2 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hnm : radius (g • y).negShift = radius y.negShift := CastSeparable.isoEqEq3 g y
  have spanUniv_33 : (g • y).mom1 = y.mom1 := GsGeo.sgMatEq A.toGsGeo g y
  have e1 := RMA.powEqMat y.negShift (g • y).negShift
  have e2 := RMA.intIoi y.negShift (g • y).negShift
  have e3A : dist y (g • y) ^ 2 = dist y.negShift (g • y).negShift ^ 2 := by
    rw [L2F.distE12 hm y (g • y), spanUniv_33]; ring
  rw [← negAddRevEq_3]
  rw [hnm] at e1 e2
  linarith
/-- 用反证法证明该结论。 -/
theorem heightTransferHlocMon (hR : HeightTransferSubmCond) (hX : SubmSubgroupEquivCond_4) (hD : MetricSpaceMulActionCond) (hF : SubgroupEquivDisjointCond) : SubgroupEquivCardCond := by
  classical
  have hT : HtTransferA := hR.2.2.2.1
  have hlocMon : SubgroupEquivSupportMonomial := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m finrankLog_3 withTopAux_4 he hAddLeFoldl
  obtain ⟨onePtD, cAux_3, hDy⟩ := id finrankLog_3
  have transferAux_4 : ∀ g : APF.Ultralimits.sgEquiv, S.SmH (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hlocMon d y S.ratFuncSubmodule g onePtD cAux_3
    exact (show A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) S.ratFuncSubmodule ∧ d.D (g • y) ≤
        S.TrdegOverCondition from ⟨a, b, c.le.trans hDy⟩)
  have htrAux : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have algMap147 : ∀ (P : Nat.Primes) (k : APF.Ultralimits.sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y :=
      fun P k => A.res5 P k y
  obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
  obtain ⟨N₀, hN₀⟩ := val6 S.W (fun P J => P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧ (∀ h : APF.Ultralimits.sgEquiv, moveVar h E = E → h • w = w) ∧
      dist (A.reduceFil P y) w ≤ e)
    (fun P J J' hJA hq hP => by
      obtain ⟨Γ, E, w, hE, hrestA⟩ := hq hP
      exact ⟨Γ, E, w, dependsOnAux_10 hE hJA, hrestA⟩)
    (fun P hP => by
      by_cases logHt8 : P ∈ B1A
      · exact ⟨∅, fun h => absurd logHt8 h⟩
      · obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := h1 P hP logHt8
        obtain ⟨J, hJA⟩ := overIndep_2.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hJA, overIndep_2, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset MAI) : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧
      (∀ h : APF.Ultralimits.sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e := fun P hP logHt8 => by
    obtain ⟨Γ, E, w, hE, hrestA⟩ := hN₀ P hP logHt8
    exact ⟨Γ, E, w, dependsOnAux_10 hE Finset.subset_union_right, hrestA⟩
  obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hd1Core : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hd2Core : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hsub1Core : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have oneInfty2 : DisjointRenamingCond I g := by
    unfold DisjointRenamingCond; exact ⟨(I ∪ N₀) \ I ∪ K', hd1Core, (ResGeo.EquivPermH.renaming hEx).1⟩
  obtain ⟨g', N', hNN', hfarAux, homMove⟩ := hF y onePtD (I ∪ N₀)
  obtain ⟨MatrixDetCond, frameAux_3, h3⟩ := hT S y (g' • y) finrankLog_3 (transferAux_4 g')
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B1A ∪ MatrixDetCond := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ B1A ∪ MatrixDetCond from fun P hP => hno P hP)
    have hc2Core := Finset.card_union_le B1A MatrixDetCond
    have hc : (S.W.card : ℝ) ≤ B1A.card + MatrixDetCond.card := by exact_mod_cast hc1.trans hc2Core
    have h0 : (0 : ℝ) ≤ MatrixDetCond.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at logHt8
  obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN P hPW logHt8.1
  obtain ⟨-, -, lamAux_82, -⟩ := h3 P hPW logHt8.2
  rw [algMap147 P g'] at lamAux_82
  have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Core hd2Core (dependsOnAux_10 primesAux_23 hsub1Core) hEx overIndep_2
  have hIndepEqHNN : Indep (moveVar g' E) E := ResGeo.indepA (homMove E primesAux_23) primesAux_23 hNN'.symm
  have heq := hD E w g g' hfix hGDivisibility.1 hIndepEqHNN
  have hlip : dist (A.reduceFil P y) (A.reduceFil P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.distBd3 P).dist_le_mul y (g • y)
  rw [algMap147 P g] at hlip
  have a1 := dist_triangle4 w (A.reduceFil P y) (g • A.reduceFil P y) (g • w)
  have a2 := dist_triangle4 (A.reduceFil P y) w (g' • w) (g' • A.reduceFil P y)
  have b1A := dist_smul g (A.reduceFil P y) w
  have b2A := dist_smul g' w (A.reduceFil P y)
  have b3A := dist_comm w (A.reduceFil P y)
  have hd' : Real.sqrt 2 * radius y.negShift ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * radius y.negShift := mul_nonneg (Real.sqrt_nonneg _) (RMA.valNN _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hfarAux, mul_pow, hs]
  have hchain : Real.sqrt 2 * radius y.negShift - (4 * e + S.algIndepEqZero) ≤ dist y (g • y) := by linarith
  have hnorm : radius ((APF.RMA.box (y) (g • y))).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) :=
    xLeSqrt_3 (RMA.valNN _) (RMA.valNN _) (by linarith) dist_nonneg
        (powEqDist g y) hchain
  obtain ⟨B2Core, hB2, h2⟩ := hT S y (g • y) finrankLog_3 (transferAux_4 g)
  refine ⟨g, oneInfty2, hnorm, ?_⟩
  unfold SmBd2 PrimesPmin.EvalGtNcard
  refine ⟨B1A ∪ B2Core, ?_, fun Q hQ hQLeB => ?_⟩
  · have hc := Finset.card_union_le B1A B2Core
    have hc' : ((B1A ∪ B2Core).card : ℝ) ≤ B1A.card + B2Core.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQLeB
    obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN Q hQ hQLeB.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQLeB.2
    rw [algMap147 Q g] at h2b
    have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Core hd2Core (dependsOnAux_10 primesAux_23 hsub1Core) hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g E) E, (APF.RMA.box (w) (g • w)), hGDivisibility.2, fun h hh => ?_, ?_⟩
    · have hA : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h E = E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show moveVar g⁻¹ (moveVar h (moveVar g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • ((APF.RMA.box (w) (g • w))) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.res Q) h w (g • w)
        _ = (APF.RMA.box (w) (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q ((APF.RMA.box (y) (g • y)))) ((APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y))) ((APF.RMA.box (w) (g • w)))
      linarith
/-- 由hR推出ArithCond_108。 -/
theorem arithFilter_3 : ArithCond_108 := fun _ _ hR hX hD hF => heightTransferHlocMon hR hX hD hF
end Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval
end
end

/- P.M99027 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.Indep
open APF APF.ResGeo Arithmetic.E.UnivFilterH
/-- 按条件分段定义elimBound_3。 -/
def elimBound_3 (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) (ω : MSS) : MSS :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n
/-- 逐点验证elimBound_3恒等式。 -/
theorem elimBoundEq_20 (I : Finset MAI) (ω : MSS) : elimBound_3 I (smSz I ω) ω = ω :=
  funext fun n => by
    unfold elimBound_3
    split_ifs with h
    · rfl
    · rfl
/-- 由elimBoundEq_20推出elimBound_3恒等式。 -/
theorem elimBoundEq_19 {I : Finset MAI} {t : (n : I) → Fin (CoordAlph.size (n : MAI))} {ω : MSS}
    (h : smSz I ω = t) :
    elimBound_3 I t ω = ω := h ▸ elimBoundEq_20 I ω
/-- 由定义得DependsOn。 -/
theorem dependsOnGtElimBound {Γ : Type} {E : MSS → Γ} {I K : Finset MAI}
    (hE : DependsOn E ((I ∪ K : Finset MAI) : Set MAI))
    (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    DependsOn (fun ω => E (elimBound_3 I t ω)) (K : Set MAI) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold elimBound_3
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)
/-- 由ExpDep.valPos22推出eventProb为正。 -/
theorem submSizePos (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    0 < eventProb (fun ω => smSz I ω = t) :=
  ExpDep.valPos22 ((ExpDep.locSmSz I).comp (· = t)) (ω := extendZero I t)
      (ExpDep.smSzEqX I t)
/-- 改写后证明该结论。 -/
theorem disjointMonoRight : SubmSubgroupEquivCond_4 := by
  intro Γ E I K K' g hDisjointEqDisjointUnionRight hKInclusion hDepPos_3 hex hind
  classical
  have hIK : Disjoint I K := hDisjointEqDisjointUnionRight.mono_right Finset.subset_union_left
  have hGDivisibility : moveVar g (smSz I) = smSz I :=
    ResGeo.Renaming.zId2 (ResGeo.EquivPermH.renaming hex).1 hDisjointEqDisjointUnionRight.symm
        (ExpDep.dependsSz I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (fun ω => E (elimBound_3 I t ω) = b) (K : Set MAI) := fun b t =>
    ExpDep.dependsOn3 (dependsOnGtElimBound hDepPos_3 t) (ExpDep.dependsGt _ (· = b))
  have integralClosureAdjoin : ∀ (a : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (moveVar g fun ω => E (elimBound_3 I t ω) = a) (K' : Set MAI) := fun a t => by
    have := ResGeo.EquivPermH.dependsOn4 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (elimBound_3 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have algebraicClosureAux_18 : ∀ t : (n : I) → Fin (CoordAlph.size (n : MAI)),
      DependsOn (fun ω => smSz I ω = t) (I : Set MAI) := fun t =>
    ExpDep.dependsOn3 (ExpDep.dependsSz I)
        (ExpDep.dependsGt _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => E (elimBound_3 I t ω) = b) = eventProb (fun ω => E ω = b) := fun b t => by
    have h1 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) =
        eventProb (fun ω => E ω = b) * eventProb (fun ω => smSz I ω = t) :=
      hind.2.2 b t
    have h2 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) =
        eventProb (fun ω => smSz I ω = t) * eventProb (fun ω => E (elimBound_3 I t ω) = b) := by
      rw [← ExpDep.mul115 (algebraicClosureAux_18 t) (hB b t) hIK]
      exact ExpDep.propextSmEq fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [elimBoundEq_19 x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [elimBoundEq_19 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (submSizePos I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t) * (eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b)) :=
                 fun a b t => by
    have hDependsOnEqLoc : DependsOn (fun ω => E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)
        ((K ∪ K' : Finset MAI) : Set MAI) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (integralClosureAdjoin a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t ∧ (E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)) := by
      refine ExpDep.propextSmEq fun ω => and_congr_right fun x => ?_
      have x' : smSz I (g.1.symm ω) = t := (congrFun hGDivisibility ω).trans x
      have s1 : (moveVar g E ω = a) ↔ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (elimBound_3 I t (g.1.symm ω)) = a
        rw [elimBoundEq_19 x']
      rw [s1, elimBoundEq_19 x, and_comm]
    rw [e1, ExpDep.mul115 (algebraicClosureAux_18 t) hDependsOnEqLoc hDisjointEqDisjointUnionRight,
      ExpDep.mul115 (hB b t) (integralClosureAdjoin a t) hKInclusion.symm,
      locE2 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (eventProb fun ω => E ω = b)]
  have hLoc : ∀ a b : Γ, Loc (fun ω => moveVar g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.locA g).evalEqZero hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have valLtOne7 : ∀ a b : Γ, eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) =
      eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b) := fun a b => by
    rw [← ExpDep.sum27 (ExpDep.locSmSz I) (hLoc a b)
        (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      ExpDep.iccEqW (ExpDep.locSmSz I) fun _ => Finset.mem_univ _, one_mul]
  have sr22 : ∀ a : Γ, eventProb (fun ω => moveVar g E ω = a) = eventProb (fun ω => E ω = a) := fun a =>
    locE2 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.locA g, hind.1, fun a b => by rw [valLtOne7, sr22]⟩,
    (hind.1.locA g).evalEqZero hind.1, ExpDep.locSmSz I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b) ∧ smSz I ω = t) =
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) :=
    ExpDep.propextSmEq fun ω => by rw [Prod.ext_iff, and_comm]
  have e3A : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b)) =
      eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) :=
    ExpDep.propextSmEq fun ω => Prod.ext_iff
  rw [e2, e3A, triple, valLtOne7, mul_comm]
/-- 逐点验证该结论。 -/
theorem locAux_39 : MetricSpaceMulActionCond := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : SameLaw (moveVar g E) (moveVar g' E) := fun c =>
    (ExpDep.locA6 h1.2.1 g c).trans (ExpDep.locA6 h1.2.1 g' c).symm
  obtain ⟨γ, hSubMemIdeal_2, vecMulVecAux⟩ := ExpDep.residualEqLog (h1.1.evalEqZero h1.2.1) (h2.1.evalEqZero h2.2.1)
    (ExpDep.extIffHE h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ vecMulVecAux
  have hk : moveVar (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun hSubMemIdeal_2 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have hCardLeG_3 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, hCardLeG_3]
/-- 验证ArithCond_106。 -/
theorem arithCond_31 : ArithCond_106 := fun _ _ => disjointMonoRight
/-- 由locAux_39推出ArithCond_113。 -/
theorem locAux_31 : ArithCond_113 := fun _ _ => locAux_39
end Arithmetic.E.UnivFilterH.WinWt.Indep
end
end

/- P.M11860 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.MatAlg
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
/-- 用反证法证明L2F.mapRank恒等式。 -/
theorem pushNegEq {L L' : Type*} [CRL L] [CRL L'] (f : L →o L') (hvAux) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : L2F.PrimesPmin φ) (hc : Continuous φ) (x : L2F L) :
    L2F.mapRank f hvAux ht (L2F.comp φ h x) = L2F.comp φ h (L2F.mapRank f hvAux ht x) := by
  refine L2F.ext (funext fun a => ?_)
  rw [L2F.stepE2]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [L2F.IntAemeasurable.stepEqTop4 h _ h1, L2F.IntAemeasurable.stepEqTop4 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [L2F.IntAemeasurable.stepEqBot4 h _ h2,
        L2F.IntAemeasurable.stepEqBot4 h _ h2,
      L2F.bot2 f hvAux]
  push_neg at h1 h2
  obtain ⟨b0A, hb0Aux⟩ := h1
  obtain ⟨b1A, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b0A, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 hb0Aux)⟩
  have hNeA : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨b1A, hb1⟩
  have hclAux : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := hclAux.csInf_mem hNeA hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [L2F.IntAemeasurable.step21 h _ hiff, L2F.IntAemeasurable.step21 h _ hiff]
  all_goals exact rfl
/-- 逐点验证SubmCondCond_7。 -/
theorem hBCard : SubmCondCond_7 := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHt8
    obtain ⟨hs, hc⟩ := hM P hP logHt8.2
    have hEImpl := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP logHt8.1 _ hEImpl⟩
    rw [hw P hP _ g hEImpl.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)
/-- 由线性关系推出SubmCondCond_8。 -/
theorem hyHB : SubmCondCond_8 := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHt8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHt8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHt8
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨(APF.RMA.box (u) (u')), fun g hg => ?_, ?_⟩
    · show (A.res P).actFil g ((APF.RMA.box (u) (u'))) = (APF.RMA.box (u) (u'))
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ (fun v w : (A.res P).M.F => APF.RMA.box v w) (hu g hg) (hu' g hg)
    · have t := (hc P hP hdimLe).2.1
      have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (u) (u')))
      linarith
/-- 改写后证明SubmCondCond_11。 -/
theorem resAux_12 : SubmCondCond_11 := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).actFil g (ξ • u) = ξ • u
    rw [GsGeo.sgAbsEq]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [AGG.resE, APF.RMA.distE]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg
/-- 由线性关系推出SubmCondCond_12。 -/
theorem evalBoundDist : SubmCondCond_12 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨u, hu, ?_⟩
  have evalBd : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y' y
  have triA := dist_triangle (A.reduceFil P y') (A.reduceFil P y) u
  linarith
/-- 改写后证明ArithCond_92。 -/
theorem resAct : ArithCond_92 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := pushNegEq (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).rank_act g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (L2F.comp φ hφ) (hu g hg))
  · have e1 : A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
      pushNegEq (A.red P (ι := Unit)) (A.rank_red P) (A.redEqTop2 P) hφ hL.continuous y
    rw [e1]
    refine ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1
end Arithmetic.E.UnivFilterH.WinWt.MatAlg
end
end
