import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits4
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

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

/- P.M68218 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial
namespace PrimeWittVectorCond_3
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 由线性关系推出属于smDep。 -/
theorem pMemSubmDep_3 {m N₀ D : ℕ} {P : psIdl K (depA 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (depAux_2 p (depA 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ smDep p _ K 1 D := by
  refine depIffSupp.2 fun a ha => ?_
  have hw : Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [depAux_2, smul_eq_mul]
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [PrimeDepCond_9.supportEq_11]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ hpmAux]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith
/-- 用归纳法证明属于smDep。 -/
theorem mulMemDep_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (psIdl K dep)} {A B : ℝ}
    {s t : psIdl K dep} (hs : s ∈ smDep p dep K ω B) (ht : t ∈ I * smDep p dep K ω A) :
    s * t ∈ I * smDep p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mulDep hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz
end PrimeWittVectorCond_3
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial
namespace PrimeCharPCond_14
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)
/-- 逐点定义depAux_80。 -/
def depAux_80 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (smDep p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := powDep (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (smDep p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mulDep (p := p) ha hb
    show a * b ∈ smDep p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring
/-- 逐点定义depAux_14。 -/
def depAux_14 (u : inrE dep) : WVD.MulSubgroups (psIdl K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}, add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb
end PrimeCharPCond_14
/-- 整理多项式得PrimeCharPCond_14。 -/
theorem depArith : PrimeCharPCond_14 := by
  intro p _ K _ _ ι dep m y
  refine ⟨Arithmetic.submoduleMatrix.ConstSaturation.wittVector_15 (m + 1) y, ?_, ?_, ?_⟩
  · rw [Arithmetic.submoduleMatrix.ConstSaturation.wittVectorEq_33]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WVD.AnalyticAtH (PrimeCharPCond_14.depAux_80 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ smDep p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := Arithmetic.submoduleMatrix.ConstSaturation.wittVector_55 (m + 1) hI j hj
    change _ ∈ smDep p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact Arithmetic.submoduleMatrix.ConstSaturation.wittVector_55 (Φ := PrimeCharPCond_14.depAux_14 K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
namespace PrimeCondCond_6
section CharZeroIntermediateFieldCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 改写后证明属于smDep。 -/
theorem algebraMapMemSubmDep (ω : ι → ℝ) (c : K) : algebraMap K (psIdl K dep) c ∈ smDep p dep K ω 0 := by
  have h := powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h
/-- 由2推出属于smDep。 -/
theorem submDepBound_2 (N : Submodule K (psIdl K dep)) {c c' : ℝ} (h : c ≤ c') {x : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) : x ∈ N * smDep p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hvAux => Submodule.mul_mem_mul hu (qMemDep2 h hvAux)) hx
omit [Fact p.Prime] in
/-- 由2推出属于N'。 -/
theorem xMemSubmDep (N N' : Submodule K (psIdl K dep)) {c : ℝ} {x : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) :
    x ∈ (N' ⊔ N) * smDep p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hvAux => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hvAux) hx
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_2 (N : Submodule K (psIdl K dep)) {c c' : ℝ} {x y : psIdl K dep}
    (hx : x ∈ N * smDep p dep K 1 c) (hy : y ∈ smDep p dep K 1 c') :
        x * y ∈ N * smDep p dep K 1 (c + c') := by
  have h : N * smDep p dep K 1 c * smDep p dep K 1 c' ≤ N * smDep p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hvAux =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mulDep hf hg) hvAux)
  exact h (Submodule.mul_mem_mul hx hy)
/-- 由整数约束推出属于Finset.range。 -/
theorem sumMemRange_2 {x y : psIdl K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ smDep p dep K 1 c)
    (hy : y ∈ smDep p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ smDep p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine qMemDep2 ?_ (mulDep (powDep hx i) (powDep hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc
end CharZeroIntermediateFieldCond
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_317 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submAux_99 r s l m + submMaxBeta_2 q m * submAux_77 s l m +
        submAux_77 s l m * (submMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ cardAux_10 q r s l m κ := by
  unfold cardAux_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : submAux_99 r s l m ≤ submAux_26 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : submAux_77 s l m ≤ submAux_26 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (submAux_26 m * l) ≤ submMaxBeta_4 s l m := by
    unfold submMaxBeta_4 totalDegreeNatDegree
    nlinarith [Nat.zero_le (submAux_26 m * s)]
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hPowEqOneLePow_37 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * submAux_99 r s l m ≤ r ^ 4 * submMaxBeta_4 s l m := by
    calc 2 * submAux_99 r s l m ≤ r * (2 * (submAux_26 m * l)) := by nlinarith
      _ ≤ r ^ 4 * submMaxBeta_4 s l m := Nat.mul_le_mul hr4 hC
  have h2 : submAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * submMaxBeta_4 s l m := by
    calc submAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ submAux_26 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (submAux_26 m * l)) := by ring
      _ ≤ r ^ 4 * submMaxBeta_4 s l m := Nat.mul_le_mul_left _ hC
  have h3 : submAux_77 s l m ≤ r ^ 4 * submMaxBeta_4 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hPowEqOneLePow_37)
  set Y := submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ (1 + 1) with hY
  have hY' : submMaxBeta_3 1 q s l m κ (1 + 1) = 64 * (submMaxBeta q s l m + κ + 1) := by
    simp [submMaxBeta_3, submMaxBeta_5]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hHahnSeriesEq : r ^ 4 * submMaxBeta_4 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * submMaxBeta_4 s l m ≤ q * r ^ 4 * submMaxBeta_4 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hOneEq_12 : submMaxBeta q s l m + κ ≤ q * r ^ 4 * Y :=
      (show submMaxBeta q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : submMaxBeta_2 q m * submAux_77 s l m = submMaxBeta q s l m := rfl
  have e : submAux_77 s l m * (submMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      submMaxBeta q s l m + submAux_77 s l m * ((r ^ 2 + 1) * r ^ 2) + submAux_77 s l m := by
    rw [← hA]; ring
  rw [hA, e, show cardAux 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold cardAux; ring]
  omega
end PrimeCondCond_6
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
namespace ArithCondCond_3
section projectiveVarieties_2
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) :
    Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 由2推出属于M'。 -/
theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx
/-- 由hQ推出smDep的上界。 -/
theorem depBound {x y : ℝ} (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => qMemDep hQ h
end projectiveVarieties_2
section exMatDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 化简后证明属于smDep。 -/
theorem depMembership_4 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    grpOver p (fun _ : ι => m + 1) K (X y) ∈ smDep p (fun _ : ι => m + 1) K 1 1 := by
  simpa using SigDep.qDep (grpDep (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))
end exMatDiagonal
section existsMatrixBlockDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
omit [Fact p.Prime] in
/-- 改写后证明属于Arithmetic.null。 -/
theorem xMemArith {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (psIdl K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ} {x : psIdl K fun _ : ι => n}
    (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k) (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
end existsMatrixBlockDiagonal
/-- 由整数约束推出乘积的上界。 -/
theorem finrankBound_10 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * cardAux 1 q r s l m κ ≤ cardAux d q r s l m κ ∧
    2 * cardAux_10 q r s l m κ + submAux_99 r s l m + κ + submMaxBeta q s l m ≤ cardAux 1 q r s l m κ / 2 ∧
    submAux_77 s l m + 2 * cardAux_10 q r s l m κ ≤ cardAux 1 q r s l m κ := by
  have hB : submMaxBeta_3 1 q s l m κ (1 + 1) ≤ submMaxBeta_3 d q s l m κ (d + 1) := by
    simp only [submMaxBeta_3]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ submMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [submMaxBeta_3, submMaxBeta_5]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : submAux_77 s l m ≤ submMaxBeta q s l m := by
    unfold submMaxBeta submMaxBeta_2; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hbeta : submAux_99 r s l m ≤ r * submMaxBeta_4 s l m := by
    have h1 : submAux_99 r s l m ≤ r * (submAux_26 m * l) := by
      unfold submAux_99
      calc submAux_26 m * ((r - 1) * l - (s + 1) * r) ≤ submAux_26 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (submAux_26 m * l) := by ring
    have h2 : submAux_26 m * l ≤ submMaxBeta_4 s l m := by
      unfold submMaxBeta_4 totalDegreeNatDegree
      have e : 2 * submAux_26 m * (l + s) = submAux_26 m * l + (submAux_26 m * l + 2 * submAux_26 m * s) := by ring
      calc submAux_26 m * l ≤ 2 * submAux_26 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * submAux_26 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ (1 + 1) with hX₁
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hBNotMemRoots : submAux_99 r s l m ≤ r ^ 4 * X₁ := hbeta.trans (Nat.mul_le_mul hr4 (by omega))
  have polynomialAux_119 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have realAux_31 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : cardAux 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [cardAux, hX₁]; ring
  have hSd : cardAux d q r s l m κ = 100 * d * q * r ^ 4 *
      (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold cardAux_10; rw [hS1]; omega
  · unfold cardAux_10; rw [hS1]; omega
end ArithCondCond_3
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
end

/- P.M13015 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace UnivSupCond_2
/-- 由ha推出smDep的上界。 -/
theorem depBound (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h
end UnivSupCond_2
/-- 由整数约束推出PrimeMvPolyCond_20。 -/
theorem subfieldInl (h₁ : PrimeCond_18) (h₂ : PrimeSubmDepCond_2) (h₃ : PrimeWittVectorCond_16)
    (h₄ : PrimeSubfieldCond_18)
    (h₅ : PrimeCond_12) (h₆ : PrimeGrpOverCond) (h₇ : PrimeMvPolyCond_11) : PrimeMvPolyCond_20 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := renameElimInr (ResGeo.PFC p) n (Sum.inl : ι → ArithAllDegreesFormCarrier_2 ι s) with hψ
  have hkkCore : k ≤ k' := by omega
  have hd : (smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k).map ψ.toLinearMap ≤
      smDep p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p) 1 k := by
    have := (h₂ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k).map ψ.toLinearMap ≤
      smDep p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p) 1 k' :=
    hd.trans (UnivSupCond_2.depBound p _ _ _ (by exact_mod_cast hkkCore))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (aevalId p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p))
      (mvPolyAux_129 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) := fun i =>
    h₇ p ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) κ (ArithAllDegreesFormCarrier_3 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p))
        (mvPolyAux_129 ρ u m i))
    hkkCore hr
  have hmapAux := h₁ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) κ (ArithAllDegreesFormCarrier_3 κ s) Unit n k k' s ψ _ _ τ
      (elimAux_28 τ) γ
    (fun j => γ j / 2) (fun j _ => grpOver p _ _ (X (u j)) ^ g j)
    (fun j _ => grpOver p _ _ (X (inrInl_11 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ submSubfield_6 p n k' (mvPolyAux_129 ρ u m) (inrInl_11 u s) g (elimAux_28 τ)
        (fun j => γ j / 2) s :=
      hmapAux (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl τ (elimAux_28 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [elimAux_28]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (grpOver p _ _ (X (u j)) ^ g j) = grpOver p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : inrInl_11 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [inrInl_11, hj]
    rw [hb]
    refine h₄ p (ArithAllDegreesFormCarrier_2 ι s) (ArithAllDegreesFormCarrier_3 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvPolyAux_129]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard
/-- 由多项式不等式推出乘积的上界。 -/
private lemma xLeMul_3 {x t J L : ℝ} (hJA : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith
/-- 由线性关系推出该结论。 -/
theorem arithAllDegreesForm_19 : NumberFieldLogCond_12 := by
  intro F _ _ ι s J z u τ U V hJA hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change localHeight (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change localHeight (U j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJA hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change localHeight (V j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJA hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard
namespace CharZeroH
variable {F : Type} [Field F] [NumberField F]
/-- 由Real.log_nonneg推出localHeight非负。 -/
theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ localHeight x :=
  Real.log_nonneg (le_max_left _ _)
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_33 : localHeight (0 : 𝓞 F) = 0 := by
  simp [localHeight, house]
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_589 : localHeight (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [localHeight, h]
/-- 分情形证明rename等条件至少一项成立。 -/
theorem renameEqZero_3 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)
/-- 由多项式不等式推出TotalDegreeCoeffCond。 -/
theorem renameInl_3 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (hJA : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : TotalDegreeCoeffCond k Q J P) :
    TotalDegreeCoeffCond (arithAllDegreesForm_12 k) Q' (2 * J) (rename (Sum.inl : ι → ArithAllDegreesFormCarrier_2 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold arithAllDegreesForm_12
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * localHeight x ≤ J → (Q' : ℝ) * localHeight x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * localHeight x ≤ Q * localHeight x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (valueNonneg_7 x)
      linarith
    rcases renameEqZero_3 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, valueEqZero_33]; linarith
/-- 分情形证明系数恒等式。 -/
theorem mvPolyEq_298 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have ec2 : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, ec2, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]
end CharZeroH
open CharZeroH in
/-- 由多项式不等式推出该结论。 -/
theorem renameInlMvPoly : NumberFieldMvPolyCond_57 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ hJA hρ hm i
  rcases i with i | j
  · refine ⟨renameInl_3 hk hQ hJA (ρ i) (hρ i).1, ?_⟩
    simp only [mvPolyAux_129, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvPolyAux_129, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold arithAllDegreesForm_12; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold arithAllDegreesForm_12; nlinarith
    · simp only [mvPolyAux_129, Sum.elim_inr]
      rcases mvPolyEq_298 (m j) (x := (Sum.inl (u j) : ArithAllDegreesFormCarrier_2 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, valueEqZero_589]; linarith
      · rw [h, valueEqZero_33]; linarith
    · simp [mvPolyAux_129, elimAux_25, (hm j).1]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open NumberField
/-- 改写后证明乘积的上界。 -/
private theorem arithBound (a b : ℤ) : Arithmetic.intHt (a * b) ≤ Arithmetic.intHt a + Arithmetic.intHt b := by
  unfold Arithmetic.intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))
/-- 借助单调性证明秩的上界。 -/
private theorem normFinrankBound_2 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    normFinrank (x * y) ≤ normFinrank x + normFinrank y := by
  unfold normFinrank
  rw [map_mul, ← add_div]
  gcongr
  exact arithBound _ _
/-- 用归纳法证明乘积的上界。 -/
private theorem normFinrankBound_4 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : normFinrank (∏ i ∈ t, f i) ≤ ∑ i ∈ t, normFinrank (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [normFinrank, Arithmetic.intHt]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (normFinrankBound_2 _ _).trans (add_le_add le_rfl ih)
/-- 化简后证明幂恒等式。 -/
private theorem powEq_391 (k : ℕ) : (arithAllDegreesForm_12 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [arithAllDegreesForm_12]
/-- 分情形证明该结论。 -/
theorem mulNeZeroProdNeZeroIff_2 : NumberFieldLogCond_11 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk hJA hL hXMemBound hM hMJ hm
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkAux : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, hCardLeG_3⟩ := hXMemBound j hj
    obtain ⟨-, hbal_2, diffExp, -⟩ := hm ⟨j, hj⟩
    have hptAux : elimAux_25 z U V (inrInl_11 u s j) = U ⟨j, hj⟩ := by simp [inrInl_11, hj, elimAux_25]
    rw [hptAux]
    refine ⟨?_, hbal_2, div_nonneg hγ zero_le_two, ?_⟩
    · unfold arithAllDegreesForm_12
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (normFinrank (U ⟨j, hj⟩) / J) := by
        refine hCardLeG_3.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (normFinrank (U ⟨j, hj⟩) / (2 * J)) = g j * (normFinrank (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [powEq_391, h3]
      linarith
  · have hsum : ∑ j, normFinrank (m j) ≤ J := by
      calc ∑ j, normFinrank (m j) ≤ ∑ _j : Fin s, Real.log (9 * finrankExp_3 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * finrankExp_3 F ^ 2) := by simp
        _ ≤ J := by
          by_cases hL0Aux : 0 ≤ Real.log (9 * finrankExp_3 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hL0Aux).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc normFinrank (M * ∏ j, m j) ≤ normFinrank M + ∑ j, normFinrank (m j) :=
          (normFinrankBound_2 _ _).trans (add_le_add le_rfl (normFinrankBound_4 _ _))
      _ ≤ k * J + J := add_le_add hMJ hsum
      _ ≤ (arithAllDegreesForm_12 k : ℝ) * (2 * J) := by
        rw [powEq_391]
        nlinarith [mul_nonneg (sub_nonneg.2 hk1Aux) hJA.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hk1Aux) (sub_nonneg.2 hk1Aux)) hJA.le]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
end

/- P.M93537 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
noncomputable section
namespace Arithmetic
namespace VerschiebungFrobeniusExistsEqPow
open APF Polynomial
section Witt
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
/-- 用归纳法证明WittVector等条件同时成立。 -/
theorem wittVectorEqCoeff_30 (y : WittVector p k) : ∀ n : ℕ,
    (∀ i < n, (y * (p : WittVector p k) ^ n).coeff i = 0) ∧
      ∀ i, (y * (p : WittVector p k) ^ n).coeff (i + n) = y.coeff i ^ p ^ n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have e : y * (p : WittVector p k) ^ (n + 1) =
        WittVector.verschiebung (WittVector.frobenius (y * (p : WittVector p k) ^ n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [e]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega),
          zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ,
        WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]
variable [PerfectRing k p]
/-- 分情形证明WittVector的等价刻画。 -/
theorem wittVectorIffCoeff_2 (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (wittVectorEqCoeff_30 p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (wittVectorEqCoeff_30 p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)
omit [PerfectRing k p] in
/-- 用外延性验证WittVector.truncate恒等式。 -/
theorem wittVectorIffCoeff_4 (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]
omit [PerfectRing k p] in
/-- 改写后证明coeff的等价刻画。 -/
theorem coeffIff_21 (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  have h0 : ∀ i < n, (x - y).coeff i = 0 ↔ (x - y).coeff i = (0 : WittVector p k).coeff i := by
    intro i _; simp
  rw [← wittVectorIffCoeff_4 p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero,
    wittVectorIffCoeff_4 p n (x - y) 0]
  simp
/-- 改写后证明属于Ideal.span。 -/
theorem idealIffCoeff_4 (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ :
        Submodule (WittVector p k) (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact wittVectorIffCoeff_2 p n x
/-- 改写后证明SMOD的等价刻画。 -/
theorem sMODIffCoeff_2 (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ :
        Submodule (WittVector p k) (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, idealIffCoeff_4, coeffIff_21]
/-- 用外延性验证IsAdicComplete。 -/
theorem completeSpace : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (sMODIffCoeff_2 p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [sMODIffCoeff_2]
    intro i hi
    exact ((sMODIffCoeff_2 p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm
end Witt
end VerschiebungFrobeniusExistsEqPow
end Arithmetic
end
end
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
section aux
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出logDiscr至少为一。 -/
theorem oneLeLogDiscr_2 : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_14 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h
/-- 逐步推得localHeight的上界。 -/
theorem lBound_8 {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : localHeight x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold localHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L
/-- 改写后证明对数恒等式。 -/
theorem infinitePlaceEqNormFinrank (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = normFinrank x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold normFinrank
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
/-- 由sum_mult_eq推出和式恒等式。 -/
theorem infinitePlaceEqFinrank_4 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq
end aux
end Arithmetic.F
end
end

/- P.M28929 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
namespace Arithmetic.RelativeForm.NumberFieldLogHeightCond_6
open Polynomial
/-- 改写后证明minpoly。 -/
theorem minpolyAlgebraMap {k F L : Type} [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F]
    [Field L] [Algebra k L] (x : F) (r : L)
    (hr : ((Algebra.lmul k F x).charpoly.map (algebraMap k L)).IsRoot r) :
    ((minpoly k x).map (algebraMap k L)).IsRoot r := by
  classical
  have : Nonempty (Fin (Module.finrank k F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := Module.finBasis k F
  set A := Algebra.leftMulMatrix b x with hAEqAdd
  have hA : aeval A (minpoly k x) = 0 := by
    rw [hAEqAdd, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set SubmCompletionIterateCond := A.map (algebraMap k L) with algebraMapAux_195
  have hCoeffMemL : aeval SubmCompletionIterateCond ((minpoly k x).map (algebraMap k L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have hmapAux : SubmCompletionIterateCond = (Algebra.ofId k L).mapMatrix A := rfl
    rw [hmapAux, Polynomial.aeval_algHom_apply, hA, map_zero]
  have hch : (Algebra.lmul k F x).charpoly = A.charpoly := by
    rw [hAEqAdd, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hch, ← Matrix.charpoly_map] at hr
  have hspec : r ∈ spectrum L SubmCompletionIterateCond := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have hmem := spectrum.subset_polynomial_aeval SubmCompletionIterateCond ((minpoly k x).map (algebraMap k L))
      ⟨r, hspec, rfl⟩
  rw [hCoeffMemL, spectrum.zero_eq] at hmem
  exact Set.mem_singleton_iff.mp hmem
end Arithmetic.RelativeForm.NumberFieldLogHeightCond_6
namespace Arithmetic.RelativeForm.NumberFieldLogHeightCond_6
open Height Height.AdmissibleAbsValues
/-- 化简后证明HasFiniteMulSupport。 -/
private theorem nonarchAbsValMax {K : Type} [Field K] [AdmissibleAbsValues K] (z : K) :
    Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  · fun_prop
/-- 整理多项式得mulHeight₁的上界。 -/
theorem mulHeightLeTotalWeight {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    (s : Finset ι) (y : ι → K)
    (x : K) (C : ℝ) (e : ℕ) (hC : 0 ≤ C)
    (hExpBound_8 : ∀ v ∈ archAbsVal (K := K), max (v x) 1 ≤ C * ∏ i ∈ s, max (v (y i)) 1 ^ e)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), max (v x) 1 ≤ ∏ i ∈ s, max (v (y i)) 1 ^ e) :
    mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e := by
  classical
  have hfin := nonarchAbsValMax (K := K)
  have hpowA : ∀ z : K, Function.HasFiniteMulSupport fun v :
      nonarchAbsVal (K := K) ↦ max (v.val z) 1 ^ e :=
    fun z ↦ by have := hfin z; fun_prop
  have hprodA : Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ ∏ i ∈ s,
      max (v.val (y i)) 1 ^ e := by
    have := hpowA; fun_prop
  have hArchAbsValEq : (archAbsVal.map fun v ↦ C * ∏ i ∈ s, max (v (y i)) 1 ^ e).prod =
      C ^ totalWeight K * ∏ i ∈ s, (archAbsVal.map fun v ↦ max (v (y i)) 1).prod ^ e := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [totalWeight, Multiset.prod_map_pow]
  have hNonarchAbsValEq_2 : ∏ᶠ v : nonarchAbsVal (K := K), ∏ i ∈ s, max (v.val (y i)) 1 ^ e =
      ∏ i ∈ s, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (y i)) 1) ^ e := by
    rw [finprod_prod_comm _ _ fun i _ ↦ hpowA (y i)]
    exact Finset.prod_congr rfl fun i _ ↦ (finprod_pow (hfin (y i)) e).symm
  calc mulHeight₁ x
      = (archAbsVal.map fun v ↦ max (v x) 1).prod * ∏ᶠ v : nonarchAbsVal (K := K),
          max (v.val x) 1 :=
        mulHeight₁_eq x
    _ ≤ (archAbsVal.map fun v ↦ C * ∏ i ∈ s, max (v (y i)) 1 ^ e).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ i ∈ s, max (v.val (y i)) 1 ^ e := by
        refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity) ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) hExpBound_8
        · exact finprod_le_finprod₀ (hfin x) (fun _ ↦ by positivity) hprodA fun v ↦ hnon v.val v.prop
        · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
    _ = C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e := by
        rw [hArchAbsValEq, hNonarchAbsValEq_2]
        simp only [mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring
/-- 逐步推得乘积的上界。 -/
private theorem prodLeMax {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type}
    [Fintype ι]
    (r : ι → K) (t : Finset ι) : v (∏ i ∈ t, r i) ≤ ∏ i, max (v (r i)) 1 := by
  rw [map_prod]
  calc ∏ i ∈ t, v (r i) ≤ ∏ i ∈ t, max (v (r i)) 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun _ _ ↦ le_max_left _ _
    _ ≤ ∏ i, max (v (r i)) 1 :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ t) (fun _ _ ↦ by positivity)
          fun _ _ _ ↦ le_max_right _ _
/-- 逐步推得max的上界。 -/
theorem maxLeCard {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type} [Fintype ι]
    (r : ι → K) (j : ℕ) :
    max (v ((Finset.univ.val.map r).esymm j)) 1 ≤ 2 ^ Fintype.card ι * ∏ i, max (v (r i)) 1 := by
  classical
  have hA : 1 ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have h2 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le h2 hA)
  rw [Finset.esymm_map_val]
  calc v (∑ t ∈ Finset.powersetCard j Finset.univ, t.prod r)
      ≤ ∑ t ∈ Finset.powersetCard j Finset.univ, v (t.prod r) := v.sum_le _ _
    _ ≤ ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset ι), ∏ i, max (v (r i)) 1 :=
        Finset.sum_le_sum fun t _ ↦ prodLeMax v r t
    _ = (Finset.powersetCard j (Finset.univ : Finset ι)).card * ∏ i, max (v (r i)) 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * ∏ i, max (v (r i)) 1 := by
        refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hA)
        rw [Finset.card_powersetCard, Finset.card_univ]
        exact_mod_cast Nat.choose_le_two_pow _ _
/-- 改写后证明max的上界。 -/
theorem maxBound_16 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvAux : IsNonarchimedean v)
    {ι : Type} [Fintype ι] (r : ι → K) (j : ℕ) :
    max (v ((Finset.univ.val.map r).esymm j)) 1 ≤ ∏ i, max (v (r i)) 1 := by
  classical
  have hA : 1 ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  refine max_le ?_ hA
  rw [Finset.esymm_map_val]
  rcases (Finset.powersetCard j (Finset.univ : Finset ι)).eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, map_zero]
    exact zero_le_one.trans hA
  · exact (hvAux.apply_sum_le_sup hs).trans
      (Finset.sup'_le hs _ fun t _ ↦ prodLeMax v r t)
end Arithmetic.RelativeForm.NumberFieldLogHeightCond_6
namespace Arithmetic.RelativeForm.NumberFieldLogHeightCond_6
open MvPolynomial
/-- 由多项式不等式推出乘积的上界。 -/
private lemma prodBound_10 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, 1 ≤ f i) (j : ι) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  have h1 : 1 ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.one_le_prod₀ (fun i _ => hf i)
  nlinarith [hf j]
/-- 逐步推得乘积的上界。 -/
private lemma supportLeProd {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d e : ℕ}
    (y : Fin d → K) (B : ℝ)
    (hB1 : 1 ≤ B) (hB : ∀ l, max (v (y l)) 1 ≤ B) (m : Fin d →₀ ℕ) (hm : ∑ i, m i ≤ e) :
    v (∏ i, y i ^ m i) ≤ B ^ e := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i, v (y i) ^ m i ≤ ∏ i, B ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (v.nonneg _) ((le_max_left _ _).trans (hB i)) _)
    _ = B ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ e := pow_le_pow_right₀ hB1 hm
/-- 改写后证明和式的上界。 -/
private lemma sumLeN {d e : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ e)
    {m : Fin d →₀ ℕ} (hm : m ∈ P.support) : ∑ i, m i ≤ e := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hP
/-- 改写后证明z.natAbs的上界。 -/
private lemma natAbsIsNonarchimedean_2 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ (z.natAbs : ℝ) := by
  rw [← v.apply_natAbs_eq]
  exact v.apply_nat_le_self _
/-- 改写后证明求值的上界。 -/
theorem maxBound_9 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d e : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : P.totalDegree ≤ e) (y : Fin d → K) (B : ℝ) (hB1 : 1 ≤ B) (hB : ∀ l, max (v (y l)) 1 ≤ B) :
    max (v (aeval y P)) 1 ≤ max (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) 1 * B ^ e := by
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB1
  have h : v (aeval y P) ≤ (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) * B ^ e := by
    rw [aeval_def, eval₂_eq', Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [map_mul, eq_intCast]
    exact mul_le_mul (natAbsIsNonarchimedean_2 v _)
        (supportLeProd v y B hB1 hB m (sumLeN hP hm))
      (v.nonneg _) (Nat.cast_nonneg _)
  refine max_le (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) ?_
  exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hBe
/-- 由线性关系推出求值的上界。 -/
theorem maxBound_10 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvAux : IsNonarchimedean v)
    {d e : ℕ} (P : MvPolynomial (Fin d) ℤ) (hP : P.totalDegree ≤ e) (y : Fin d → K) (B : ℝ)
    (hB1 : 1 ≤ B)
    (hB : ∀ l, max (v (y l)) 1 ≤ B) :
    max (v (aeval y P)) 1 ≤ B ^ e := by
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB1
  refine max_le ?_ hBe
  rw [aeval_def, eval₂_eq']
  rcases P.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  obtain ⟨m, hm, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hvAux)
    (g := fun m => algebraMap ℤ K (P.coeff m) * ∏ i, y i ^ m i) h
  refine hle.trans ?_
  rw [map_mul, eq_intCast]
  have hc : v ((P.coeff m : ℤ) : K) ≤ 1 := hvAux.apply_intCast_le_one (map_zero_le v 1) (map_one v)
    (fun a => map_neg_eq_map v a)
  have hmonAux := supportLeProd v y B hB1 hB m (sumLeN hP hm)
  calc v ((P.coeff m : ℤ) : K) * v (∏ i, y i ^ m i) ≤ 1 * B ^ e :=
        mul_le_mul hc hmonAux (v.nonneg _) zero_le_one
    _ = B ^ e := one_mul _
/-- 由线性关系推出max的上界。 -/
theorem maxLeRange_2 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d : ℕ} (hd : 0 < d)
    (a : Fin d → K) (x : K)
    (hx : x ^ d + ∑ l, a l * x ^ (l : ℕ) = 0) :
    max (v x) 1 ≤ d * ∏ l, max (v (a l)) 1 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hA1 : 1 ≤ ∏ l, max (v (a l)) 1 := Finset.one_le_prod₀ (fun l _ => le_max_right _ _)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rcases le_or_gt (v x) 1 with hx1 | hx1
  · rw [max_eq_right hx1]
    exact one_le_mul_of_one_le_of_one_le hn hA1
  rw [max_eq_left hx1.le]
  have hxd : x ^ (n + 1) = -∑ l, a l * x ^ (l : ℕ) := eq_neg_of_add_eq_zero_left hx
  have hS : v x * v x ^ n ≤ (∑ l, v (a l)) * v x ^ n := by
    rw [← pow_succ', ← map_pow, hxd, map_neg_eq_map, Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp l.is_lt))
        (v.nonneg _)
  have hxS : v x ≤ ∑ l, v (a l) := le_of_mul_le_mul_right hS (pow_pos (by linarith) n)
  calc v x ≤ ∑ l, v (a l) := hxS
    _ ≤ ∑ _l : Fin (n + 1), ∏ l, max (v (a l)) 1 := Finset.sum_le_sum fun l _ =>
        (le_max_left _ _).trans (prodBound_10 (fun l => max (v (a l)) 1)
            (fun _ => le_max_right _ _) l)
    _ = ((n + 1 : ℕ) : ℝ) * ∏ l, max (v (a l)) 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- 由线性关系推出max的上界。 -/
theorem maxLeRange_3 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvAux : IsNonarchimedean v)
    {d : ℕ} (a : Fin d → K) (x : K) (hx : x ^ d + ∑ l, a l * x ^ (l : ℕ) = 0) :
    max (v x) 1 ≤ ∏ l, max (v (a l)) 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hx
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hA1 : 1 ≤ ∏ l, max (v (a l)) 1 := Finset.one_le_prod₀ (fun l _ => le_max_right _ _)
  rcases le_or_gt (v x) 1 with hx1 | hx1
  · rw [max_eq_right hx1]
    exact hA1
  rw [max_eq_left hx1.le]
  have hxd : x ^ (n + 1) = -∑ l, a l * x ^ (l : ℕ) := eq_neg_of_add_eq_zero_left hx
  obtain ⟨l, -, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hvAux)
    (g := fun l : Fin (n + 1) => a l * x ^ (l : ℕ)) Finset.univ_nonempty
  have hS : v x * v x ^ n ≤ v (a l) * v x ^ n := by
    rw [← pow_succ', ← map_pow, hxd, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp l.is_lt))
        (v.nonneg _)
  have hxa : v x ≤ v (a l) := le_of_mul_le_mul_right hS (pow_pos (by linarith) n)
  exact hxa.trans ((le_max_left _ _).trans
    (prodBound_10 (fun l => max (v (a l)) 1) (fun _ => le_max_right _ _) l))
end Arithmetic.RelativeForm.NumberFieldLogHeightCond_6
end

/- P.M66628 -/
/- 在给定相对次数下比较各项的误差。 -/
section
section
noncomputable section
namespace Arithmetic.RothCore.SubspaceCore
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 取infiniteNormCore为⨆ i : Fin n, w (x i)。 -/
def infiniteNormCore (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)
/-- 取finiteNormCore为⨆ i : Fin n, v (x i)。 -/
def finiteNormCore (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)
/-- 以乘积定义relativeLogHeightCore。 -/
def relativeLogHeightCore (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNormCore w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNormCore v x
/-- 取对数定义affHt。 -/
def affHt (x : Fin n → K) : ℝ := Real.log (relativeLogHeightCore x) / (Module.finrank ℚ K : ℝ)
/-- 由affHt构造formHeightCore。 -/
def formHeightCore (l : Fin n → K) : ℝ := affHt (Fin.cons 1 l : Fin (n + 1) → K)
/-- 用上确界定义listHeightCore。 -/
def listHeightCore {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeightCore (L r)
/-- 以乘积定义idealAbsNorm。 -/
def idealAbsNorm (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
/-- 取对数定义prodMemF。 -/
def prodMemF {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeightCore L + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)
end Arithmetic.RothCore.SubspaceCore
end
end
end

/- P.M05209 -/
/- 在给定相对次数下比较各项的误差。 -/
section
section
noncomputable section
namespace Arithmetic.RothCore.SubspaceCore
open NumberField Matrix
/-- 要求affHt恒等式。 -/
def NumberFieldAffineHeightCond_4 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affHt (fun i => ι (x i)) = affHt x
end Arithmetic.RothCore.SubspaceCore
end
end
section
noncomputable section
namespace Arithmetic.RothCore.SubspaceCore
open NumberField Height
/-- 改写后证明InfinitePlace.mk。 -/
theorem infinitePlaceEq_4 {K : Type} [Field K] [NumberField K]
    (G : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, G w ^ w.mult = ∏ φ : K →+* ℂ, G (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => G (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => G w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]
/-- 改写后证明Fin为零。 -/
theorem valueEqZero_355 {K : Type} [Field K] [NumberField K] (n : ℕ) : relativeLogHeightCore (0 : Fin n → K) = 0 := by
  have h : ∀ w : InfinitePlace K, infiniteNormCore w (0 : Fin n → K) = 0 := fun w => by simp [infiniteNormCore]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [relativeLogHeightCore, Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, zero_pow w.mult_ne_zero]),
    zero_mul]
/-- 改写后证明mulHeight恒等式。 -/
theorem relativeLogHeightEqHeight_2 {K : Type} [Field K] [NumberField K] {n : ℕ} {x : Fin n → K}
    (hx : x ≠ 0) : relativeLogHeightCore x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
section Extension
variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
open scoped Classical in
/-- 用外延性验证基数恒等式。 -/
theorem univEqFinrank_2 (ψ : F →+* ℂ) :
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
/-- 改写后证明乘积恒等式。 -/
theorem infinitePlaceEq_7 {n : ℕ} (x : Fin n → F) :
    ∏ w : InfinitePlace M, infiniteNormCore w (fun i => algebraMap F M (x i)) ^ w.mult =
      (∏ v : InfinitePlace F, infiniteNormCore v x ^ v.mult) ^ Module.finrank F M := by
  classical
  rw [infinitePlaceEq_4, infinitePlaceEq_4, ← Finset.prod_pow]
  have hG : ∀ φ : M →+* ℂ, infiniteNormCore (InfinitePlace.mk φ) (fun i => algebraMap F M (x i)) =
      infiniteNormCore (InfinitePlace.mk (φ.comp (algebraMap F M))) x := fun φ => by
    simp only [infiniteNormCore, InfinitePlace.apply, RingHom.comp_apply]
  simp_rw [hG]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : M →+* ℂ => φ.comp (algebraMap F M))
    (fun φ => infiniteNormCore (InfinitePlace.mk (φ.comp (algebraMap F M))) x)]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => infiniteNormCore (InfinitePlace.mk ψ) x)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert univEqFinrank_2 (M := M) ψ
/-- 逐点验证乘积恒等式。 -/
theorem finitePlaceEq {n : ℕ} (y : Fin n → 𝓞 F) (hy : y ≠ 0) :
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
/-- 分情形证明mulHeight恒等式。 -/
theorem heightEq {n : ℕ} (x : Fin n → F) :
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
  have toExtAux_19 : (fun i => algebraMap F M (y i : F)) ≠ 0 := by
    rw [hMulVecEqZero]
    refine smul_ne_zero hNM fun h => hx (funext fun i => ?_)
    exact (algebraMap F M).injective (by simpa using congr_fun h i)
  have hyO : y ≠ 0 := fun h => hy0 (by rw [h]; rfl)
  rw [← mulHeight_smul_eq_mulHeight x hNF, ← hyx,
    ← mulHeight_smul_eq_mulHeight (fun i => algebraMap F M (x i)) hNM, ← hMulVecEqZero,
    NumberField.mulHeight_eq hy0, NumberField.mulHeight_eq toExtAux_19, mul_pow,
    ← finitePlaceEq y hyO]
  congr 1
  exact infinitePlaceEq_7 (fun i => (y i : F))
/-- 分情形证明algebraMap恒等式。 -/
theorem relativeLogHeightEq {n : ℕ} (x : Fin n → F) :
    relativeLogHeightCore (fun i => algebraMap F M (x i)) = relativeLogHeightCore x ^ Module.finrank F M := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, valueEqZero_355, valueEqZero_355, zero_pow Module.finrank_pos.ne']
  have hx' : (fun i => algebraMap F M (x i)) ≠ 0 := fun h =>
    hx (funext fun i => (algebraMap F M).injective (by simpa using congr_fun h i))
  rw [relativeLogHeightEqHeight_2 hx, relativeLogHeightEqHeight_2 hx', heightEq]
/-- 改写后证明affHt恒等式。 -/
theorem affineHeightEq_7 {n : ℕ} (x : Fin n → F) :
    affHt (fun i => algebraMap F M (x i)) = affHt x := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have hk : (0 : ℝ) < Module.finrank F M := Nat.cast_pos.mpr Module.finrank_pos
  rw [affHt, affHt, relativeLogHeightEq, Real.log_pow, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  rw [mul_comm (Module.finrank ℚ F : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'
end Extension
/-- 由Algebra推出该结论。 -/
theorem toAlgebraAux : NumberFieldAffineHeightCond_4 := by
  intro F M _ _ _ _ ι n x
  let _ : Algebra F M := ι.toAlgebra
  exact affineHeightEq_7 (M := M) x
end Arithmetic.RothCore.SubspaceCore
end
end
end

/- P.M57821 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 要求该量为正。 -/
def PrimeCond_15 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J
end Arithmetic.E.AtomRulesTh
end

/- P.M64596 -/
/- 将每条规则要求的格元素及其交统一列出。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
/-- 先列规则的两个基本表达式，再逐项列出配对时需要的交。 -/
def unifEqRoot (T : Arithmetic.FinRules) (s : UFRep) : List (sm6 (RelativeAt T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]
end Arithmetic.E.AtomRulesTh
end
end

/- P.M08194 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 要求saMvP2的上界。 -/
def ArithOrderReductionHypotheses_7 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (b : Bool) (x : sm6 (Arithmetic.IhCases T.ι T.V)),
  saMvP2 (up T s b x) ≤ 7 * m ^ 2 * saMvP2 x
/-- 要求saMvP2恒等式。 -/
def ArithRulesCond_3 : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ r ∈ T.rules,
  saMvP2 (r.K T.o) = 1 + (r.pl.map fun f => saMvP2 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) ∧
    (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k
/-- 要求G.UFRep.M等条件同时成立。 -/
def ArithOrderReductionHypotheses_5 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) ∧
  (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a)
/-- 要求up。 -/
def ArithOrderReductionHypotheses_4 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ x : sm6 (Arithmetic.IhCases T.ι T.V),
  x.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) → (up T s false x).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a)
/-- 要求up。 -/
def ArithOrderReductionHypotheses_6 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (Arithmetic.IhCases.t z U θ : Arithmetic.IhCases T.ι T.V).SrLam T.k →
  (up T s true (.atom (.t z U θ))).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a)
/-- 要求求值的上界。 -/
def ArithLatticeCond_3 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (b : Bool)
  (x : sm6 (Arithmetic.IhCases T.ι T.V)), (up T s b x).eval val ≤ (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val
/-- 要求求值的上界。 -/
def ArithLatticeCond : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (β : G.InrD T.dep),
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩
/-- 要求求值的上界。 -/
def ArithLatticeCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (r : Arithmetic.SmRules T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val
/-- 要求乘积的上界。 -/
def ArithRelativeInequalityAt : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε) (v : Option T.V) (x : sm6 (RelativeAt T)), x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x ≤ w →
  -((3 * (saMvP2 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
/-- 要求求值的上界。 -/
def ArithRelativeInequalityAt_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : sm6 (RelativeAt T)),
  x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → x'.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x + saMvP2 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
/-- 要求该结论。 -/
def ArithCond_169 : Prop := ArithRelativeInequalityAt → ArithRelativeInequalityAt_2
/-- 要求和式的上界。 -/
def ArithOrderReductionHypotheses_11 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
/-- 要求该结论。 -/
def ArithOrderReductionHypotheses_8 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_5 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_11
/-- 要求L.ixA的上界。 -/
def ArithOrderReductionHypotheses_10 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
/-- 要求该结论。 -/
def ArithOrderReductionHypotheses_9 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_11 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses_10
/-- 要求乘积的上界。 -/
def ArithOrderReductionHypotheses : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
/-- 要求该结论。 -/
def ArithCond_189 : Prop := ArithOrderReductionHypotheses_10 → ArithRelativeInequalityAt → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithLatticeCond_3 → ArithLatticeCond → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses
/-- 要求unifEqRoot等条件同时成立。 -/
def ArithOrderReductionHypotheses_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) ∧ saMvP2 x ≤ 35 * m ^ 3) ∧ ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ unifEqRoot T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ unifEqRoot T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ unifEqRoot T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ unifEqRoot T s
/-- 要求该结论。 -/
def ArithCond_146 : Prop := ArithOrderReductionHypotheses_7 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_2
/-- 要求差的上界。 -/
def LatticeRelCond : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [RLat L₁] [Lattice L₂] [RLat L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |RLat.val a - RLat.val a'| ≤ α → |RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')| ≤ β →
  |RLat.rel a b - RLat.rel a' b'| ≤ α + β
/-- 要求乘积的上界。 -/
def SumCond_3 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
/-- 要求幂的上界。 -/
def ArithCond_174 : Prop := ∀ (k m : ℕ) (C γ spanList : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * spanList → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)
end Arithmetic.E.AtomRulesTh
end
end

/- P.M88900 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open scoped NNReal
namespace ForallMemMapMemToList
variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ}
/-- 改写后证明商至多为一。 -/
theorem oneBound_132 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num
/-- 化简后证明Pi.single至多为一。 -/
theorem singleDep (β β' : G.InrD T.dep) : (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNeA
  · simp
  · simp [hNeA]
/-- 由定义得所需的β存在。 -/
theorem rangeE (h : T.ArBd) (l : T.ι) : ∃ β : G.InrD T.dep, G.InrD.submatId β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩
/-- 用外延性验证基数的上界。 -/
theorem cardBound_46 (h : T.ArBd) : Fintype.card (G.InrD T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.InrD T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.InrD T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)
/-- 由G.sgEval推出G.sgEval的上界。 -/
theorem depLePow (h : T.ArBd) (U : Finset T.ι) : G.sgEval T.dep U ≤ T.k ^ 2 := by
  unfold G.sgEval
  exact (Finset.card_le_univ _).trans (cardBound_46 h)
/-- 由succ_le_of_lt推出大小关系。 -/
theorem logBd2 (h : OrderHypotheses T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this
/-- 由多项式不等式推出幂的上界。 -/
theorem cardLePow6 (h : OrderHypotheses T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]
/-- 由线性关系推出s.A的上界。 -/
theorem powBoundAux_1506 (h : OrderHypotheses T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Core := s.cartanMatrixPosDef
  rw [abs_le]; constructor <;> linarith
/-- 由线性关系推出乘积的上界。 -/
theorem addLePow_205 (h : OrderHypotheses T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Core := s.cartanMatrixPosDef
  have hMulEqMulLeMulOfNonnegRight_3 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.valPos7.le
  have hN := h.N
  have hMulEqMulPos_16 : 0 < s.ε * s.N := mul_pos s.ε_pos s.valPos7
  rw [abs_le]; constructor <;> linarith
/-- 由线性关系推出乘积的上界。 -/
theorem mulLePow_121 (h : OrderHypotheses T s m) {γ : ℝ} (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right hValueNonneg_24 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg hValueNonneg_24 s.valPos7.le
  rw [abs_le]; constructor <;> linarith
/-- 由线性关系推出乘积的上界。 -/
theorem depLogBound (h : OrderHypotheses T s m) (U : Finset T.ι) {θ : ℝ} (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.sgEval T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hnb : (G.sgEval T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.sgEval T.dep U ≤ m ^ 2 := (depLePow h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have hA0Core := s.cartanMatrixPosDef
  have hDepEqMulLeMul : (G.sgEval T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA hA0Core.le (sq_nonneg _)
  have toIntegerAux : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have hDepEqMulNonneg : 0 ≤ (G.sgEval T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) hA0Core.le
  have hNBound_7 : θ * s.N ≤ θ := mul_le_of_le_one_right hValuePos_26 h.N
  have hMulEqMulNonneg_70 : 0 ≤ θ * s.N := mul_nonneg hValuePos_26 s.valPos7.le
  rw [abs_le]; constructor <;> linarith
/-- 改写后证明SrLam等条件同时成立。 -/
theorem relativeInequalityAtIntegral (h : OrderHypotheses T s m) (β : G.InrD T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.intE (V := Pt T) T.dep β α) ∧ RelativeAt.DistH T (G.UFRep.intE (V := Pt T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨singleDep β β', singleDep β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact oneBound_132
/-- 改写后证明SrLam等条件同时成立。 -/
theorem relativeInequalityAtSingle (h : OrderHypotheses T s m) (β : G.InrD T.dep) :
    RelativeAt.SrLam T m (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) ∧ RelativeAt.DistH T (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨zero_le_one, singleDep β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact oneBound_132
  · have := cardLePow6 h
    have := logBd2 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity
/-- 改写后证明SrLam等条件同时成立。 -/
theorem relativeInequalityAt_28 (h : OrderHypotheses T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (hSc4 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.evRange (V := Pt T) T.dep s ω γ) ∧ RelativeAt.DistH T (G.UFRep.evRange (V := Pt T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hSc4
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.InrD.submatId β)
  rw [hβ]
  exact hl
/-- 改写后证明SrLam。 -/
theorem relativeInequalityAt_27 (h : OrderHypotheses T s m) {y : Pt T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (hValuePos_26 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    RelativeAt.SrLam T m (G.UFRep.opTgt (V := Pt T) T.dep s y U θ) := by
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, depLogBound h U hValuePos_26 (hθ.trans hk), hy⟩
  · show (if G.InrD.submatId β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.InrD.submatId β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact oneBound_132
/-- 改写后证明G.UFRep.M。 -/
theorem depAux_64 (h : OrderHypotheses T s m) :
    (G.UFRep.M (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  have hDepEq_5 : ∀ β, (G.UFRep.dep7 (V := Pt T) T.dep s β).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) :=
    fun β => ⟨relativeInequalityAtIntegral h β (powBoundAux_1506 h), relativeInequalityAtSingle h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := rangeE h.wf l
  have hNeA : (Finset.univ : Finset (G.InrD T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.UFRep.M
  split
  · rename_i he
    exact absurd he hNeA
  · exact (sm6.smIffAll ..).2 ⟨hDepEq_5 _, List.forall_mem_map.2 fun β _ => hDepEq_5 β⟩
/-- 由h.wf.ne推出G.UFRep.psIdl。 -/
theorem depAux_57 (h : OrderHypotheses T s m) :
    (G.UFRep.psIdl (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨depAux_64 h, (sm6.forAllD ..).2 ⟨relativeInequalityAt_28 h (fun _ => le_rfl) ⟨l, oneBound_132⟩
    (mulLePow_121 h zero_le_one (logBd2 h)), List.forall_mem_map.2 fun β _ => relativeInequalityAtIntegral h β (addLePow_205 h)⟩⟩
end ForallMemMapMemToList
open ForallMemMapMemToList
/-- 由depAux_64推出该结论。 -/
theorem depAux_43 : ArithOrderReductionHypotheses_5 := fun _ _ _ h => ⟨depAux_64 h, depAux_57 h⟩
/-- 改写后证明该结论。 -/
theorem relativeInequalityAtDistCond : ArithOrderReductionHypotheses_4 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine sm6.ForAllA.accCard (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have hDecEq : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), ⟨relativeInequalityAt_27 h hDecEq.1.1 hDecEq.1.2.1 hDecEq.1.2.2 (fun _ => hDecEq.2), rfl⟩⟩,
      sm6.ForAllA.mono hfix (depAux_57 h)⟩
  | c ω γ =>
    have hDecEq : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), hfix _ (relativeInequalityAt_28 h hDecEq.1 hDecEq.2.1
      (mulLePow_121 h hDecEq.2.2.1 (hDecEq.2.2.2.trans hk)))⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩
/-- 化简后证明该结论。 -/
theorem hokRelativeInequalityAt : ArithOrderReductionHypotheses_6 := by
  intro T s m h z U θ hok
  have hok' : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := hok
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h),
    ⟨relativeInequalityAt_27 h hok'.1 hok'.2.1 hok'.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩
end Arithmetic.E.AtomRulesTh
end
end

/- P.M46796 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 验证l.sum的上界。 -/
theorem sumBound_68 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_68 l x hx).trans (Nat.le_add_left _ _)
/-- 验证l.map的上界。 -/
theorem sumBound_67 {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumBound_67 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
/-- 验证l.flatMap的上界。 -/
theorem flatMapLeSum {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatMapLeSum g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
/-- 由多项式不等式推出ArithCond_146。 -/
theorem rulesForAllData : ArithCond_146 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have hMaxEqEq : ∀ r ∈ T.rules, (up T s true r.S).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have hForAllDataEq_2 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hForAllDataEq_3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hRules_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hallAux : ∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hMaxEqEq r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_2 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_3 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hRules_2 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hupAux : ∀ (b : Bool) x, saMvP2 (up T s b x) ≤ c * saMvP2 x := fun b x => hW T s m h b x
  have hrule : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ c * (3 * saMvP2 (r.K T.o)) := by
    intro r hr
    have hS1 : saMvP2 (up T s true r.S) ≤ c := by simpa [SmRules.S, saMvP2] using hupAux true r.S
    have hK := hupAux false (r.K T.o)
    have hplAux : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ (r.pl.map fun f => c * (saMvP2 f.P + 1 + 1 + 1)).sum := by
      refine flatMapLeSum _ _ _ r.pl fun f _ => ?_
      have h1 := hupAux false f.P
      have h2 : saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [saMvP2] using hupAux true (.atom (.t r.z {f.ϖ} r.θ))
      show saMvP2 (up T s true r.S) + saMvP2 (up T s false f.P) +
        (saMvP2 (up T s true r.S) + saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have htLeRk := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => saMvP2 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (saMvP2 f.P + 1)).sum :=
      sumBound_67 _ _ r.pl fun f _ => by
        have := APF.PPM.WittGeo.oneBd17 f.P
        omega
    rw [List.sum_map_mul_left] at hplAux htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * saMvP2 (r.K T.o) = c + c * (r.pl.map fun f => saMvP2 f.P + 1).sum := by rw [htLeRk]; ring
    have e0 : saMvP2 (up T s true r.S ⊓ up T s false (r.K T.o)) =
        saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have coeff52 : ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 := by
    have h1 := flatMapLeSum _ saMvP2 (fun r => c * (3 * saMvP2 (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * saMvP2 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((unifEqRoot T s).map saMvP2).sum ≤ c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hallAux x hx, (sumBound_68 _ _ (List.mem_map_of_mem hx)).trans coeff52⟩, coeff52, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ unifEqRoot T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M42227 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 由定义得ForAllA的等价刻画。 -/
theorem forAllDataIff_2 {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl
/-- 用归纳法证明saMvP2的上界。 -/
theorem accCardLeMul {α β : Type} (g : α → sm6 β) (c : ℕ) (hg : ∀ a, saMvP2 (g a) ≤ c) (x : sm6 α) :
    saMvP2 (x.accCard g) ≤ c * saMvP2 x := by
  induction x with
  | atom a => simpa [sm6.accCard, saMvP2] using hg a
  | sup x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
/-- 由整数约束推出saMvP2恒等式。 -/
theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 由整数约束推出saMvP2恒等式。 -/
theorem submEqSum_5 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm118 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm118]
  | a :: l => by
    have ih := submEqSum_5 x₀ l
    simp only [sm6.sm118] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 验证l.map恒等式。 -/
theorem submEq_124 {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => sm6.atom (f b)).map saMvP2).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, submEq_124 f l, saMvP2]
    omega
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : UFRep) {V : Type} [Zero V]
/-- 逐点验证saMvP2的上界。 -/
theorem depLeMax : saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) ≤ 2 * max (Fintype.card (G.InrD dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.InrD dep))
  rw [Finset.card_univ] at hlen
  unfold G.UFRep.M
  split
  · simp only [saMvP2]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [submEqSum_5, List.map_map]
    have hfunCore : (saMvP2 ∘ G.UFRep.dep7 dep s (V := V) : G.InrD dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [hfunCore, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : saMvP2 (G.UFRep.dep7 dep s β : sm6 (G.DepTight dep V)) = 2 := rfl
    rw [h2]
    omega
/-- 由整数约束推出saMvP2恒等式。 -/
theorem depEq_56 : saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + Fintype.card (G.InrD dep) := by
  have h := sumEq_49 (sm6.atom (G.UFRep.evRange dep s 1 1 : G.DepTight dep V))
    ((Finset.univ : Finset (G.InrD dep)).toList.map fun β => sm6.atom (G.UFRep.intE dep β (s.A + s.ε * s.N)))
  rw [submEq_124, Finset.length_toList, Finset.card_univ] at h
  show saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + saMvP2 (sm6.sm45 _ _) = _
  rw [h]
  simp only [saMvP2]
  omega
/-- 由定义得saMvP2恒等式。 -/
theorem depEq_70 (a : Arithmetic.IhCases ι V) : saMvP2 (G.UFRep.S dep s a) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) := by
  cases a <;> rfl
/-- 由整数约束推出saMvP2的上界。 -/
theorem depLeMax_2 (a : Arithmetic.IhCases ι V) :
    saMvP2 (G.UFRep.S dep s a) ≤ 5 * max (Fintype.card (G.InrD dep)) 1 + 2 := by
  rw [depEq_70, depEq_56]
  have h1 := depLeMax dep s (V := V)
  have h2 : Fintype.card (G.InrD dep) ≤ max (Fintype.card (G.InrD dep)) 1 := le_max_left _ _
  omega
/-- 用外延性验证基数的上界。 -/
theorem cardBound_46 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.InrD dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.InrD dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.InrD dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc
end UFRep
/-- 由整数约束推出该结论。 -/
theorem cardDep : ArithOrderReductionHypotheses_7 := by
  intro T s m h b x
  have hk := h.wf.card
  have hAddBound_18 : Fintype.card (G.InrD T.dep) ≤ m ^ 2 := by
    have h1 := cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hm2Aux : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : Arithmetic.IhCases T.ι T.V,
      saMvP2 (G.UFRep.S (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := depLeMax_2 (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)
    have h4 : max (Fintype.card (G.InrD T.dep)) 1 ≤ m ^ 2 := max_le hAddBound_18 hm2Aux
    generalize m ^ 2 = M at *
    omega
  exact accCardLeMul _ _ hS x
/-- 改写后证明ArithRulesCond_3。 -/
theorem ruleUnfold : ArithRulesCond_3 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic.SmRules.K at hK
  rw [sm6.forAllD] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold Arithmetic.SmRules.K
    rw [sumEq_49, List.map_map]
    rfl
  · have hf' := (forAllDataIff_2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((sm6.atomIff _ _).1 hf'.2).1⟩
end Arithmetic.E.AtomRulesTh
end
end

/- P.M62936 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeft
variable (p : ℕ) [Fact p.Prime]
open Classical in
/-- 按条件分段定义finsuppWeight_11。 -/
def finsuppWeight_11 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0
/-- 由定义得eNNReal_3恒等式。 -/
theorem eNNRealEqFinsuppWeight {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    eNNReal_3 p x A = ∑' b, finsuppWeight_11 p x A b := rfl
/-- 化简后证明analyticAtMatrix非零。 -/
theorem valueNeZero_236 {s m : ℕ} (v : Fin s × Fin m) : analyticAtMatrix p v ≠ 0 := by
  simp [analyticAtMatrix, (Fact.out : p.Prime).ne_zero]
/-- 化简后证明Fin。 -/
theorem finsuppBd2 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (valueNeZero_236 p v) b).trans hb
/-- 分情形证明和式恒等式。 -/
theorem countEqENNReal {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * countA {b | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ A b} =
        eNNReal_3 p x A * (1 - x)⁻¹ := by
  simp only [countA, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, eNNRealEqFinsuppWeight, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [finsuppWeight_11, if_pos hA, ← sumEqPow_2]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (analyticAtMatrix p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [finsuppWeight_11, Set.indicator_apply, hA]
end Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeft
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
/-- 由hl推出WVD.ToSum.Z。 -/
theorem ltOfLtOfLe_5 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WVD.ToSum.Z m w) :
    WVD.ToSum.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)
/-- 由WVD.ToSum.Z构造该量。 -/
def addSubgroupWittVector_2 (n : ℕ) : AddSubgroup (WittVector p S) := {
  carrier := {w | WVD.ToSum.Z n w}, add_mem' hx hy := (WVD.depSR.coeff17 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl }
variable (p S) in
/-- 由toNat构造wittVector_85。 -/
def wittVector_85 [CharP S p] : WVD.MulSubgroups (WittVector p S) where
  F x := addSubgroupWittVector_2 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := ltOfLtOfLe_5 (by omega) (WVD.ToSum.Z.mul ha hb)
/-- 由整数约束推出Monotone。 -/
theorem monotoneWittVector_6 [CharP S p] : Monotone (wittVector_85 p S).F :=
  fun _ _ hxy _ hw => ltOfLtOfLe_5 (by omega) hw
/-- 分情形证明系数恒等式。 -/
theorem coeffEq_214 {n : ℕ} (x y : WittVector p S) (hy : WVD.ToSum.Z n y) :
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
/-- 用归纳法证明WVD.ToSum.Z等条件同时成立。 -/
theorem coeffEq_215 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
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
/-- 改写后证明系数恒等式。 -/
theorem coeffEq_139 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WVD.ToSum.Z n w) :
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
/-- 逐点验证系数恒等式。 -/
theorem evalEq_179 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WVD.depSR.algIndepEqZero j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WVD.depSR.algIndepEqZero j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WVD.depSR.wittVecE26 j (a i)
  exact WVD.wittIffCoeff.1 h 0 (Nat.zero_le j)
/-- 用外延性验证WVD.ToSum.Z等条件同时成立。 -/
theorem subsemiringDepEqCoeff_2 (a : WittVector p S) (j : ℕ) :
    WVD.ToSum.Z (j + 1) (a - WVD.depSR.algIndepEqZero j a) ∧ (a - WVD.depSR.algIndepEqZero j a).coeff (j + 1) =
        a.coeff (j + 1) := by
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
/-- 逐点验证该结论。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith_4 : ∀ (p : ℕ) [Fact p.Prime],
    Arithmetic.submoduleMatrix.elim2.ArithSubmMatrixCond_17 p := by
  intro p _
  unfold Arithmetic.submoduleMatrix.elim2.ArithSubmMatrixCond_17 Arithmetic.submoduleMatrix.elim2.CharPWittVectorCond
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WVD.depSR.algIndepEqZero j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZImpl : ∀ i, WVD.ToSum.Z (j + 1) (h i) := fun i => (subsemiringDepEqCoeff_2 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittVector_85 p S) 0
      (j + 1) P.totalDegree t h P monotoneWittVector_6
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      ltOfLtOfLe_5 (by simp) (hZImpl i)⟩) le_rfl).2
  have hAevalEq_67 : t + h = a := by funext i; simp [hh]
  rw [hAevalEq_67] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hGt_15 : WVD.ToSum.Z (j + 2) R := ltOfLtOfLe_5 (by simp; omega) hT'
  have htermA : ∀ i ∈ (Finset.univ : Finset σ), WVD.ToSum.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => ltOfLtOfLe_5 (by simp) (WVD.ToSum.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (hZImpl i))
  have hsum := coeffEq_215 Finset.univ _ (j + 1) htermA
  have hY := WVD.depSR.coeff17 hsum.1 (ltOfLtOfLe_5 (by omega) hGt_15)
  have ePCore : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [ePCore, coeffEq_214 _ _ hY.1, hY.2, hsum.2, hGt_15 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffEq_139 _ _ (hZImpl i), ht, evalEq_179, (subsemiringDepEqCoeff_2 (a i) j).2]
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD
variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]
/-- 以求和定义mvPolyAux_421。 -/
def mvPolyAux_421 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel
/-- 由定义得mvPolyAux_421恒等式。 -/
theorem mvPolyEqEval_14 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    mvPolyAux_421 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl
/-- 要求属于Ψ.F。 -/
def EvalPderivCond_3 (c : Λ →+* W) (Ψ : WVD.MulSubgroups W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    mvPolyAux_421 c a h P ∈ Ψ.F (κ * d - 2 * δ)
variable {c : Λ →+* W} {Ψ : WVD.MulSubgroups W} {κ δ : ℕ} {a h : σ → W}
/-- 改写后证明EvalPderivCond_3。 -/
theorem EvalPderivCond_3.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : EvalPderivCond_3 c Ψ κ δ a h d P)
    (hQ : EvalPderivCond_3 c Ψ κ δ a h d Q) : EvalPderivCond_3 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2
/-- 化简后证明EvalPderivCond_3。 -/
theorem EvalPderivCond_3.aevalIff (d : ℕ) : EvalPderivCond_3 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp
/-- 由线性关系推出EvalPderivCond_3。 -/
theorem EvalPderivCond_3.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : EvalPderivCond_3 c Ψ κ δ a h d P) : EvalPderivCond_3 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩
/-- 化简后证明EvalPderivCond_3。 -/
theorem arithSubmMatrix_39 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    EvalPderivCond_3 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [mvPolyEqEval_14]
/-- 分情形证明EvalPderivCond_3。 -/
theorem EvalPderivCond_3.genMvPoly (hΨ : Monotone Ψ.F) (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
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
      rw [mvPolyEqEval_14, mvPolyEqEval_14, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [hrem]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)
/-- 用归纳法证明EvalPderivCond_3。 -/
theorem EvalPderivCond_3.succPowSucc_4 (hΨ : Monotone Ψ.F)
    (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : EvalPderivCond_3 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    EvalPderivCond_3 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.genMvPoly hΨ integerAux_19 i
/-- 用归纳法证明EvalPderivCond_3。 -/
theorem sumGtMonomial (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (integerAux_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    EvalPderivCond_3 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact arithSubmMatrix_39 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.succPowSucc_4 hΨ integerAux_19 x b
/-- 改写后证明MvPolyMonotoneCond。 -/
theorem asSumSumInduction : MvPolyMonotoneCond := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc integerAux_19 hg
  have hP : EvalPderivCond_3 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (EvalPderivCond_3 c Ψ κ δ a h g) (fun _ _ => EvalPderivCond_3.add)
      (EvalPderivCond_3.aevalIff g) fun m hm => ?_
    exact (sumGtMonomial hΨ hc integerAux_19 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [mvPolyEqEval_14] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
end Arithmetic.submoduleMatrix.elim2
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open scoped ENNReal
/-- 逐点验证eNNReal_3恒等式。 -/
theorem eNNReal_6 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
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
/-- 改写后证明eNNReal_3不等。 -/
theorem eNNReal_14 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [eNNReal_6]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : analyticAtMatrix p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'
/-- 用幂运算定义arithSubmMatrix_67。 -/
def arithSubmMatrix_67 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)
/-- 改写后证明幂恒等式。 -/
theorem powEq_246 {N : ℕ} (hN : N ≠ 0) : arithSubmMatrix_67 N ^ N = 2⁻¹ := by
  unfold arithSubmMatrix_67
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]
/-- 由rpow_pos推出arithSubmMatrix_67为正。 -/
theorem valuePos_106 (N : ℕ) : 0 < arithSubmMatrix_67 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)
/-- 用反证法证明arithSubmMatrix_67小于一。 -/
theorem oneStrictBound_27 {N : ℕ} (hN : N ≠ 0) : arithSubmMatrix_67 N < 1 := by
  by_contra h
  have h1 : 1 ≤ arithSubmMatrix_67 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [powEq_246 hN] at h1
  exact absurd h1 (by norm_num)
end Arithmetic.submoduleMatrix.elim2
/-- 由hN推出ENNRealENNRealCond_4。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith_2 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_4 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := Arithmetic.submoduleMatrix.elim2.oneStrictBound_27 hN
  exact ⟨_, Arithmetic.submoduleMatrix.elim2.valuePos_106 _, hx, Arithmetic.submoduleMatrix.elim2.powEq_246 hN,
    Arithmetic.submoduleMatrix.elim2.eNNReal_14 p hx⟩
end
end
end

/- P.M94384 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open WVD
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}
omit [Fact p.Prime] in
/-- 借助单调性证明AnalyticAtH。 -/
theorem CoeffCond_6.mulLeMulOfNonnegRightGcongr (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtH Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))
omit [Fact p.Prime] in
/-- 由线性关系推出CoeffCond_6。 -/
theorem CoeffCond_6.mono (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) (h : γ ≤ δ) :
    CoeffCond_6 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)
/-- 改写后证明CoeffCond_6。 -/
theorem CoeffCond_6.aevalIff : CoeffCond_6 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _
/-- 由hj推出CoeffCond_6。 -/
theorem CoeffCond_6.add (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) (hb : CoeffCond_6 p Φ α γ m b) :
    CoeffCond_6 p Φ α γ m (a + b) :=
  fun j hj => (AnalyticAtH.add (ha.mulLeMulOfNonnegRightGcongr hΦ hj) (hb.mulLeMulOfNonnegRightGcongr hΦ hj)) j le_rfl
/-- 由hj推出CoeffCond_6。 -/
theorem CoeffCond_6.exAlgClos (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) : CoeffCond_6 p Φ α γ m (-a) :=
  fun j hj => (AnalyticAtH.exAlgClos (ha.mulLeMulOfNonnegRightGcongr hΦ hj)) j le_rfl
/-- 用归纳法证明CoeffCond_6。 -/
theorem CoeffCond_6.mprA (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, CoeffCond_6 p Φ α γ m (c i)) : CoeffCond_6 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CoeffCond_6.aevalIff
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
omit [Fact p.Prime] in
/-- 由hj推出CoeffCond_6。 -/
theorem CoeffCond_6.coeffCond_11 (hΦ : Monotone Φ.F) (ha : AnalyticAtH Φ γ m a) : CoeffCond_6 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (ha j hj)
omit [Fact p.Prime] in
/-- 由多项式不等式推出CoeffCond_6。 -/
theorem CoeffCond_6.coeffCond_14 (hΦ : Monotone Φ.F) (ha : AnalyticAtH Φ γ m a) (h0 : a.coeff 0 = 0) :
    CoeffCond_6 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
/-- 改写后证明CoeffCond_6。 -/
theorem CoeffCond_6.wittVec6 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    CoeffCond_6 p Φ α γ m (ToSum.wittVec6 p i x) := by
  intro j _
  rw [ToSum.wittVecE18]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _
/-- 改写后证明CoeffCond_6。 -/
theorem CoeffCond_6.congr (ha : CoeffCond_6 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : CoeffCond_6 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj
/-- 整理多项式得CoeffCond_6。 -/
theorem CoeffCond_6.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a)
    (hb : CoeffCond_6 p Φ α δ m b) :
    CoeffCond_6 p Φ α (γ + δ) m (a * b) := by
  refine CoeffCond_6.congr (a := (∑ i ∈ Finset.range (m + 1), ToSum.wittVec6 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), ToSum.wittVec6 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine CoeffCond_6.mprA hΦ fun i hi => CoeffCond_6.mprA hΦ fun l hl => ?_
    rw [ToSum.wittVecE34]
    apply CoeffCond_6.wittVec6
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← ToSum.wittVec28, ← ToSum.wittVec28]
/-- 由CoeffCond_6构造addSubgroupWittVector。 -/
def addSubgroupWittVector (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) := {
  carrier := {a | CoeffCond_6 p Φ α γ m a}, add_mem' ha hb := CoeffCond_6.add hΦ ha hb
  zero_mem' := CoeffCond_6.aevalIff
  neg_mem' ha := CoeffCond_6.exAlgClos hΦ ha }
/-- 由hΦ构造wittVector_92。 -/
def wittVector_92 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : WVD.MulSubgroups (WittVector p S) where
  F γ := addSubgroupWittVector hΦ α γ m
  one := by
    show CoeffCond_6 p Φ α 0 m 1
    exact CoeffCond_6.coeffCond_11 hΦ AnalyticAtH.ackMem
  mul {x y u v} hu hvAux := by
    show CoeffCond_6 p Φ α (x + y) m (u * v)
    exact CoeffCond_6.mul hΦ hu hvAux
/-- 分情形证明系数恒等式。 -/
theorem coeffEqWittVector_3 (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have selA : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2A := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [selA]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + b2A)) := by
    have singleIdentity : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have evalIdentity : WittVector.select P b + b2A = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -singleIdentity - evalIdentity
  have hab := depSR.coeff17 (hi a) (hi b)
  have hcab := depSR.coeff17 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [selA]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [selA]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [selA]; simp [P]
    have h3 : b2A.coeff j = b.coeff j := by rw [selA]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [selA]
      simp [P, hl]
omit [Fact p.Prime] in
/-- 由多项式不等式推出AnalyticAtH。 -/
theorem CoeffCond_6.wittVectorStrictBound (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtH Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have selA : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [selA]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _
/-- 改写后证明属于Φ.F。 -/
theorem CoeffCond_6.coeffMemPow_3 (hΦ : Monotone Φ.F) (ha : CoeffCond_6 p Φ α γ m a)
    (hb : CoeffCond_6 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F
        ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [coeffEqWittVector_3]
  exact (AnalyticAtH.add (ha.wittVectorStrictBound hΦ hj) (hb.wittVectorStrictBound hΦ hj)) j le_rfl
/-- 用归纳法证明属于coeff。 -/
theorem CoeffCond_6.coeffMembership_4 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, CoeffCond_6 p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, CoeffCond_6 p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (CoeffCond_6.coeffMemPow_3 hΦ (h i (Finset.mem_insert_self _ _)) (CoeffCond_6.mprA hΦ hmem) hj)
      (ih hmem)
end Arithmetic.submoduleMatrix.elim2
/-- 由定义得CharPMonotoneCond。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.CharPMonotoneCond p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨wittVector_92 hΦ α m, fun γ δ h a ha => CoeffCond_6.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨CoeffCond_6.coeffCond_11 hΦ ha, fun h0 => CoeffCond_6.coeffCond_14 hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => CoeffCond_6.coeffMembership_4 hΦ t c hc hjm⟩
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
namespace ArithSubmMatrixCond_3
open MvPolynomial WVD
section wittVector_124
/-- 按条件分段定义stepTerminationBy。 -/
def stepTerminationBy {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then stepTerminationBy step k else 0) j
termination_by j
/-- 改写后证明stepTerminationBy恒等式。 -/
theorem stepEq_26 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstepA : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    stepTerminationBy step j = step (stepTerminationBy step) j := by
  rw [stepTerminationBy]
  exact hstepA _ _ _ fun k hk => by simp [hk]
end wittVector_124
section Degree
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
/-- 改写后证明pderiv的上界。 -/
theorem pderivEqZero {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _
end Degree
section Basic
/-- 由定义得系数恒等式。 -/
theorem subsemiringDepEqCoeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (depSR.algIndepEqZero j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl
end Basic
section Witt
variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]
variable {s : ℕ}
variable [Fact p.Prime] {H g : ℕ} {Φ : TotalTop K R s H} {y : R} {ξ : Fin s → R}
end Witt
end ArithSubmMatrixCond_3
end Arithmetic.submoduleMatrix.elim2
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
section Weight
variable {p : ℕ}
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqInl {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]
/-- 改写后证明Finsupp.weight的上界。 -/
theorem finsuppBound_3 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [finsuppEqInl, finsuppEqInl]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)
/-- 由split_ifs推出analyticAtMatrix的上界。 -/
theorem unfoldLeMulOfPosLeftLe {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : mvPolynomialWittVector_3 p i v ≤ analyticAtMatrix p v := by
  unfold mvPolynomialWittVector_3 analyticAtMatrix
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _
variable [Fact p.Prime]
/-- 逐步推得Finsupp.weight的上界。 -/
theorem finsuppBound_8 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (analyticAtMatrix p) b := by
  have hvAux : 0 < analyticAtMatrix p v := by
    unfold analyticAtMatrix
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [finsuppEqInl]
  calc b v ≤ b v * analyticAtMatrix p v := Nat.le_mul_of_pos_right _ hvAux
    _ ≤ ∑ u, b u * analyticAtMatrix p u :=
      Finset.single_le_sum (f := fun u => b u * analyticAtMatrix p u) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)
/-- 用外延性验证Fin。 -/
theorem finsuppBd2 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((finsuppBound_8 b v).trans hb)⟩, ?_⟩
  ext v
  simp
end Weight
section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)
end Shell
section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H)
end Degree
section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H : ℕ} (Φ : TotalTop K R s H)
end Edge
section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H g m : ℕ} {Φ : TotalTop K R s H} {B : Type} [DecidableEq B] (𝒯 : RootParFinrankBoundJacData p K Φ g B)
  (η : B → Fin m → mvPolyWittVector_2 R s m) (N : ℕ)
end Frames
section EqnsCarrier
variable {s m : ℕ}
variable (K : Type) [Field K]
end EqnsCarrier
section Arithmetic
end Arithmetic
end Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
end
end
section
namespace Arithmetic.submoduleMatrix.elim2
/-- 用归纳法证明维数的上界。 -/
theorem finrankBound_34 {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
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
/-- 用外延性验证SubmFinrankCond_5。 -/
theorem finrankBoundUniv : ∀ (K : Type) [Field K], SubmFinrankCond_5 K := by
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
end
