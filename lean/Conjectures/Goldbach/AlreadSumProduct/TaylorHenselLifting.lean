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

/-! 通过泰勒展开逐次提升方程的解。 -/

/- P.M41261 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial Arithmetic.One
section Defs
variable {L : Type} [Field L] [CharZero L]
/-- 规定所列各项系数条件。 -/ def PowerSeriesCoeffCond_2 (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1
/-- 要求存在满足条件的整数 e。 -/ def PowerSeriesCoeffCond_4 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧ w (powerSeriesCoeff s - ρ * e) < 1
/-- 规定 w (powerSeriesCoeff x) ≤ B。 -/ def PowerSeriesMonicCond_4 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCond_2 w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (powerSeriesCoeff x) ≤ B
/-- 要求存在 e 使 ¬ q ∣ e.den。 -/ def PowerSeriesMonicCond_3 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCond_2 w n g → PowerSeriesCoeffCond_4 w q ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff x - ρ * e) < 1
end Defs
/-- 规定所列各项次数条件。 -/ def PowerSeriesEvalCond : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1), PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
    (∑ k ∈ Finset.range (g.natDegree + 1),
        (k : L) * (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * powerSeriesCoeff y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * powerSeriesCoeff ((hasseDeriv k g).eval a) = 0
/-- 规定 PowerSeries.coeff 0 y 非零。 -/ def PowerSeriesMonicCond : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L), P.Monic →
  (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 → PowerSeries.coeff 0 y ≠ 0
/-- 规定所列各项系数条件。 -/ def AbsValEvalCond : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤ w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k
/-- 要求存在满足所列约束的 a。 -/ def CharZeroIsAlgClosedCond_50 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (derivativeAux n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (aevalDerivative n k g).eval ((hasseDeriv k g).eval a) = 0)
/-- 限制 max 1 (w (m.factorial : L))⁻¹ 的上界。 -/ def CharZeroAbsValCond_4 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (m d : ℕ), m ≤ d →
  max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹
/-- 要求存在 f 使 ¬ q ∣ f.den。 -/ def AbsValPrimeCond_2 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L) (e : ℕ → ℚ) (y : L),
  q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 → ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))
/-- 规定 w (j - ρ * (f : L)) < 1。 -/ def CharZeroAbsValCond_2 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ) (ρ j : L) (z padicAlgCl_2 : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 → ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (padicAlgCl_2 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * padicAlgCl_2 i = 0 →
  w (j - ρ * (f : L)) < 1
/-- 规定 PowerSeriesMonicCond_4 的适用条件。 -/ def CharZeroIsAlgClosedCond_68 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ),
  n + 1 ≤ d → PowerSeriesMonicCond_4 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    PowerSeriesMonicCond_4 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))
/-- 规定条件 PowerSeriesMonicCond_4 w (n + 1) 1。 -/ def CharZeroIsAlgClosedCond_67 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n : ℕ),
  n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → PowerSeriesMonicCond_4 w n 1 → PowerSeriesMonicCond_4 w (n + 1) 1
/-- 规定条件 PowerSeriesMonicCond_3 w q ρ (n + 1)。 -/ def CharZeroIsAlgClosedCond_66 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (q n : ℕ) (ρ : L),
  q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    PowerSeriesMonicCond_3 w q ρ n → PowerSeriesMonicCond_3 w q ρ (n + 1)
/-- 规定条件 CharZeroIsAlgClosedCond_50。 -/ def ArithVariantsCond_5 : Prop := CharZeroIsAlgClosedCond_24 → IsDomainAevalCond → PowerSeriesMonicCond → CharZeroIsAlgClosedCond_50
/-- 规定条件 CharZeroIsAlgClosedCond_68。 -/ def ArithVariantsCond_12 : Prop := CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsValEvalCond → CharZeroIsAlgClosedCond_50 → CharZeroAbsValCond_4 → CharZeroIsAlgClosedCond_68
/-- 规定条件 CharZeroIsAlgClosedCond_67。 -/ def ArithVariantsCond_11 : Prop := CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsValEvalCond → CharZeroIsAlgClosedCond_50 → CharZeroIsAlgClosedCond_67
/-- 规定条件 CharZeroIsAlgClosedCond_66。 -/ def ArithVariantsCond_4 : Prop :=
  CharZeroIsAlgClosedCond_12 → PowerSeriesMonicCond → PowerSeriesEvalCond → AbsValEvalCond → CharZeroIsAlgClosedCond_50 → AbsValPrimeCond_2 → CharZeroAbsValCond_2 → CharZeroIsAlgClosedCond_66
section MaxCandidateOrderCond
variable {L : Type} [Field L] [CharZero L]
/-- 证明条件 PowerSeriesMonicCond_4 w 0 B。 -/ private theorem polynomialEqOneOfMonicNatDegree_2 (w : AbsoluteValue L ℝ) (B : ℝ) : PowerSeriesMonicCond_4 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero
/-- 证明条件 PowerSeriesMonicCond_3 w q ρ 0。 -/ private theorem polynomialEqOneOfMonicNatDegree (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) : PowerSeriesMonicCond_3 w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero
end MaxCandidateOrderCond
/-- 证明条件 ArithOneCond_2。 -/ theorem boundMax (h₁ : PowerSeriesEvalCond) (h₂ : PowerSeriesMonicCond) (h₃ : AbsValEvalCond) (h₄ : ArithVariantsCond_5)
    (h₅ : CharZeroAbsValCond_4) (h₆ : AbsValPrimeCond_2) (h₇ : CharZeroAbsValCond_2) (h₈ : ArithVariantsCond_12) (h₉ : ArithVariantsCond_11) (h₁₀ : ArithVariantsCond_4) :
    ArithOneCond_2 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have existsSubalgebraIsAlgebraic := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg hdegAux hx hx0 hsym
    have bound : ∀ m ≤ d, PowerSeriesMonicCond_4 w m ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree_2 w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have idealEq_2 : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
        ∀ m ≤ d, PowerSeriesMonicCond_3 w q ρ m := by
      intro q ρ hq hDLtQ hna hwq hρ m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg hdegAux hsym x hx hx0, ?_⟩
    intro q ρ hq hDLtQ hna hwq hρ hcong
    exact idealEq_2 q ρ hq hDLtQ hna hwq hρ n hn g hg hdegAux hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg hdegAux hx hna hd hsym
    have powDvdIdeal : ∀ m ≤ d, PowerSeriesMonicCond_4 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree_2 w _
      | succ m ih => intro hm; exact existsSubalgebraIsAlgebraic L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [powerSeriesCoeff]
    · exact powDvdIdeal n hn g hg hdegAux hsym x hx hx0
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M19858 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial Arithmetic.One
namespace ArithVariantsCond_4
section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}
/-- 证明 w (m : L) = 1。 -/ theorem oneEq_24 (hw : IsNonarchimedean w) (hq : q.Prime) (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ q ∣ m) : w (m : L) = 1 := by
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have hq1Aux : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul, hwq] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : (q : ℝ)⁻¹ * w (m.gcdB q : L) < 1 :=
    calc _ ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hint _) (by positivity)
      _ < 1 := by rw [mul_one]; exact hq1Aux
  exact absurd hmax (not_le.mpr (max_lt ha hb'))
/-- 证明 w (r : L) ≤ 1。 -/ theorem oneBound_23 [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime) (hwq : w (q : L) = (q : ℝ)⁻¹)
    {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, oneEq_24 w hw hq hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 证明 w (m.factorial : L) = 1。 -/ theorem factorialEqOne (hw : IsNonarchimedean w) (hq : q.Prime) (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : m < q) : w (m.factorial : L) = 1 :=
  oneEq_24 w hw hq hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)
end Values
section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]
/-- 证明 g.coeff k ∈ rangeCoeff_2 (n + 1) g。 -/ theorem coeffMemAdd_4 {n k : ℕ} (g : R[X]) (hk : k ≤ n) : g.coeff k ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))
/-- 证明 s ∈ rangeCoeff_2 (n + 1) g。 -/ theorem sMemAdd_2 {n : ℕ} {g : R[X]} {s : R} (hs : s ∈ rangeCoeff_2 n (derivativeAux n g)) :
    s ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_left _ (List.mem_append_right _ hs)
/-- 证明 s ∈ rangeCoeff_2 (n + 1) g。 -/ theorem sMemAdd {n k : ℕ} {g : R[X]} (hk : k ≤ n) {s : R}
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  rw [rangeCoeff_2]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hs⟩)
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqN [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hcoeff : ∀ m, (derivativeAux n g).coeff m = ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * (m + 1)) := fun m => by
    rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative]
  have htop : (derivativeAux n g).coeff n = 1 := by
    rw [hcoeff, ← hd, hg.coeff_natDegree, one_mul, Algebra.smul_def,
      show ((n : R) + 1) = algebraMap ℚ R (n + 1) by simp, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm), zero_mul, smul_zero]
  have hdegAux : (derivativeAux n g).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdegAux, htop], hdegAux⟩
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqN_2 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
end Symbols
section Hasse
variable {R : Type} [CommRing R]
/-- 由外延性得 hasseDeriv (n + 1) g = 1。 -/ theorem hasseDerivEqOne {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) : hasseDeriv (n + 1) g = 1 := by
  ext m
  rw [hasseDeriv_coeff, coeff_one]
  rcases m with _ | m
  · simp [← hd, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
/-- 证明 (hasseDeriv k g).eval 0 = g.coeff k。 -/ theorem hasseDerivEqCoeff (k : ℕ) (g : R[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp
end Hasse
section IdealEqRangeBoundCond
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}
/-- 证明 w (u * v) < 1。 -/ theorem valuationLtOne_22 {u v : L} (hu : w u ≤ 1) (hvAux : w v < 1) : w (u * v) < 1 := by
  rw [map_mul]
  calc w u * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right hu (w.nonneg _)
    _ < 1 := by rw [one_mul]; exact hvAux
/-- 给出 (derivative G).eval 1 的等价表达式。 -/ theorem derivativeEqRange {G : L[X]} {N : ℕ} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ i ∈ Finset.range (N + 1), (i : L) * G.coeff i := by
  rw [derivative_eval, sum_over_range' G (fun _ => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun i _ => by simp only [one_pow, mul_one]; ring
/-- 选取 e 使 ¬ q ∣ e.den。 -/ theorem denEqPow [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime) (hwq : w (q : L) = (q : ℝ)⁻¹) {ρ : L}
    (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {singleIdentity f : ℚ} (hSingleEqDivisibility : ¬ q ∣ singleIdentity.den) (hf : ¬ q ∣ f.den)
    (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = (q : ℝ) ^ (-(singleIdentity : ℝ))) (hy : w y₀ = (q : ℝ) ^ (-(f : ℝ)))
    (hjaImpl : w (a₁ / a₀ - ρ * singleIdentity) < 1) (hjy : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = (q : ℝ) ^ (-(e : ℝ)) ∧ w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1Aux : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos hq0Aux _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos hq0Aux _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * singleIdentity) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (singleIdentity - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have hvAux : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (oneBound_23 w hw hq hwq hr) (by rw [w.map_neg]; exact oneBound_23 w hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have hyeq : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← hyeq]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (valuationLtOne_22 w hu hjaImpl) (valuationLtOne_22 w hvAux hjy) (valuationLtOne_22 w hρ ?_)
    rw [mul_comm]
    exact valuationLtOne_22 w (hdiff singleIdentity f hSingleEqDivisibility hf) hu'
  · refine ⟨singleIdentity, hSingleEqDivisibility, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (valuationLtOne_22 w hu hjaImpl) (valuationLtOne_22 w hvAux hjy) (valuationLtOne_22 w hρ ?_)
    rcases hyx.lt_or_eq with hylt | hyeq
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact valuationLtOne_22 w (hdiff f singleIdentity hf hSingleEqDivisibility) hv'
    · have hfe : (q : ℝ) ^ (-(f : ℝ)) = (q : ℝ) ^ (-(singleIdentity : ℝ)) := by rw [← hy, ← ha, hyeq, heq]
      have h := congrArg (Real.logb q) hfe
      rw [Real.logb_rpow hq0Aux hq1Aux.ne', Real.logb_rpow hq0Aux hq1Aux.ne', neg_inj] at h
      have h' : f = singleIdentity := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos
end IdealEqRangeBoundCond
end ArithVariantsCond_4
open ArithVariantsCond_4 in
/-- 证明条件 ArithVariantsCond_4。 -/ theorem posPowerSeries : ArithVariantsCond_4 := by
  intro hB hU hT hN hP h2 hJA L _ _ _ w q n ρ hq hnq hw hwq hρ ih g hg hd hsbAux hscAux x hx hx0
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have htLeRk : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hsbAux s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, hcvImpl⟩ := hP L w n g x hg hd htLeRk hx
  have charZeroSubEqZero := monicEqN hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff a - ρ * e) < 1 := fun ha0 =>
    ih _ charZeroSubEqZero.1 charZeroSubEqZero.2 (fun s hs => hsbAux s (sMemAdd_2 hs))
      (fun s hs => hscAux s (sMemAdd_2 hs)) a (ha.resolve_left ha0) ha0
  have hC : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasseDerivEqCoeff] at hc0 ⊢
        obtain ⟨e, he1, he2Impl⟩ := hscAux _ (coeffMemAdd_4 g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using he2Impl⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have hmcImpl := monicEqN_2 n k g
        exact ih _ hmcImpl.1 hmcImpl.2 (fun s hs => hsbAux s (sMemAdd (by omega) hs))
          (fun s hs => hscAux s (sMemAdd (by omega) hs)) _ (hcvImpl ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasseDerivEqOne hg hd, powerSeriesCoeff]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with hydef
  have hXEqHydef : x = a + y := by rw [hydef]; ring
  obtain ⟨hsum, mat954⟩ := hT L g a y (by rw [← hXEqHydef]; exact hx) hy1 hcz
  rw [hd] at hsum mat954
  have htRank : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) = PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨hG1Aux, differentiableAt33, hgx, hfarAux, hCoeffMemSubring⟩ := hN L w (g.map PowerSeries.constantCoeff) (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [htRank, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have hRenameEq : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have hCoeffEqPowerSeries : ∀ k, G.coeff k = PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [hCoeffMemSubring k, hasseDeriv_map, htRank, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivativeEqRange hRenameEq]
    simp_rw [hCoeffEqPowerSeries]
  have hSumMemRange_3 : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) ≠ 0 := by
    rw [← hG', differentiableAt33]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have hPowerSeriesBound : ∀ k ≤ n + 1, w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k hRenameEq hG1Aux hfarAux).2 hw
    rwa [factorialEqOne w hw hq hwq hnq, inv_one, one_mul, hCoeffEqPowerSeries, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 → ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hC k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by simp [hasseDerivEqOne hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1) (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk hk0Aux => ⟨(he k hk hk0Aux).1, (he k hk hk0Aux).2.1⟩)
  have hPowerSeriesDistinct_5 : ∀ k ≤ n + 1, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧ w (powerSeriesCoeff ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk hz0Aux
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul hz0Aux)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul hq0Aux.le, ← Real.rpow_add hq0Aux]
    congr 1
    push_cast
    ring
  have hjy := hJA L w q (n + 1) ρ (powerSeriesCoeff y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => powerSeriesCoeff ((hasseDeriv k g).eval a)) e f hq hw hwq hρ hf1 hsum hSumMemRange_3 hPowerSeriesBound hPowerSeriesDistinct_5 mat954
  by_cases ha0 : a = 0
  · rw [hXEqHydef, ha0, zero_add]
    exact ⟨f, hf1, hf2, hjy⟩
  obtain ⟨singleIdentity, hSingleEq_17, hAddEqBy_11, hSingleEq_19⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← hXEqHydef]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := denEqPow w hw hq hwq hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) hSingleEq_17 hf1 hyx' hAddEqBy_11 hf2 hSingleEq_19 hjy
  refine ⟨ex, h1, by rw [hXEqHydef, map_add]; exact h2, ?_⟩
  rw [powerSeriesCoeff, hXEqHydef, map_add, map_add]
  exact h3
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M75601 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
namespace ArithVariantsCond_12
open Polynomial Arithmetic.One
variable {L : Type} [Field L] [CharZero L]
/-- 证明 P.coeff k = 0。 -/ theorem coeffEqZero_25 {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (hs : ∀ s ∈ rangeCoeff_2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqN {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hle : (derivativeAux n g).natDegree ≤ n := by
    unfold derivativeAux
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (derivativeAux n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [derivativeAux, Polynomial.coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) = algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqN_2 (n k : ℕ) (g : (PowerSeries L)[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 证明所列各项多项式取值条件。 -/ theorem sMemRangeCoeff {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ rangeCoeff_2 n (derivativeAux n g) → s ∈ rangeCoeff_2 (n + 1) g) ∧
    (∀ k ≤ n, s ∈ rangeCoeff_2 n (aevalDerivative n k g) → s ∈ rangeCoeff_2 (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ rangeCoeff_2 (n + 1) g) := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩
omit [CharZero L] in
/-- 证明 hasseDeriv (n + 1) g = 1。 -/ theorem hasseDerivEqOne {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, h1, C_1]
omit [CharZero L] in
/-- 证明 (hasseDeriv k g).eval 0 = g.coeff k。 -/ theorem hasseDerivEqCoeff (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
omit [CharZero L] in
/-- 给出 PowerSeries.coeff 0 (p.eval a) 的等价表达式。 -/ theorem powerSeriesEq (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
    eval₂_hom]
omit [CharZero L] in
/-- 给出 (derivative G).eval 1 的等价表达式。 -/ theorem derivativeEqRange {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k), Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring
omit [CharZero L] in
/-- 化简左端为 PowerSeries.coeff 1 s。 -/ theorem powerSeriesEq_13 {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * powerSeriesCoeff s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [powerSeriesCoeff]
  · rw [powerSeriesCoeff]
    field_simp
/-- 估计 2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M 的上界。 -/ theorem logBd5 {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have hToListEqSublist : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have hd1Aux : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hCardEqBy_9 : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hd1Aux) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]
end ArithVariantsCond_12
open Polynomial Arithmetic.One ArithVariantsCond_12 in
/-- 证明条件 ArithVariantsCond_12。 -/ theorem maxFactorial_4 : ArithVariantsCond_12 := by
  intro hCB hUInclusion hIdealEq hNCImpl scaleAux_5 hFLeM_2 L _ _ _ w d n hnd ih g hg hdegAux hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with hMdefA
  set c := 4 * (d : ℝ) * 4 ^ d * M with hCEqAdd
  set B := c ^ n with hBdefA
  have hM : 1 ≤ M := le_max_left _ _
  have hd1Aux : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1Aux (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have hDerivativeEqBy_2 : PowerSeriesCoeffCond_2 w n (derivativeAux n g) := by
    intro s hs
    exact hsym s (sMemRangeCoeff.1 hs)
  have hAevalDerivativeEqBy : ∀ k ≤ n, PowerSeriesCoeffCond_2 w n (aevalDerivative n k g) := by
    intro k hk s hs
    exact hsym s (sMemRangeCoeff.2.1 k hk hs)
  have hCoeffEq_23 : ∀ k ≤ n, w (powerSeriesCoeff (g.coeff k)) ≤ 1 := fun k hk => (hsym _ (sMemRangeCoeff.2.2 k hk rfl)).2
  obtain ⟨hMaxBound_2, hDd⟩ := monicEqN hg hdegAux
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    hUInclusion L g x hg (coeffEqZero_25 hg hdegAux fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, hcvImpl⟩ := scaleAux_5 L w n g x hg hdegAux (fun s hs => (hsym s hs).1) hx
  have hLogNonneg : powerSeriesCoeff (0 : PowerSeries L) = 0 := by simp [powerSeriesCoeff]
  have logAux_152 : powerSeriesCoeff (1 : PowerSeries L) = 0 := by simp [powerSeriesCoeff]
  have hALeB : w (powerSeriesCoeff a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [hLogNonneg, map_zero]
      linarith
    · exact ih _ hMaxBound_2 hDd hDerivativeEqBy_2 a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (hUInclusion L _ a hMaxBound_2 (coeffEqZero_25 hMaxBound_2 hDd fun s hs => (hDerivativeEqBy_2 s hs).1)
        (ha.resolve_left ha0) ha0)
  have hTotalLePow : ∀ k < n + 1 + 1, w (powerSeriesCoeff ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, hLogNonneg, map_zero]
      linarith
    by_cases hknAux : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hasseDerivEqCoeff]
        exact (hCoeffEq_23 k hknAux).trans hB
      · obtain ⟨hCm, carrierAux_16⟩ := monicEqN_2 n k g
        exact ih _ hCm carrierAux_16 (hAevalDerivativeEqBy k hknAux) _ (hcvImpl ha0 k hknAux) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasseDerivEqOne hg hdegAux, eval_one, logAux_152, map_zero]
      linarith
  rcases hy with hy0 | hyuAux
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (powerSeriesCoeff x) ≤ B := hALeB
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have hNeA : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply hyuAux
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← powerSeriesEq, hx, map_zero]
  have valuationAlgebraMap_5 : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨hG1Aux, differentiableAt33, hgd, hCoeffMemSubring, hEBd2⟩ := hNCImpl L w _ _ _ hg0 hNeA valuationAlgebraMap_5
  have hRenameEq : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans hdegAux.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at hG1Aux differentiableAt33 hCoeffMemSubring hEBd2 hRenameEq
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k = G.coeff k := by
    intro k
    rw [hEBd2 k, powerSeriesEq, ← hasseDeriv_map, map_sub]
  obtain ⟨-, hT2Impl⟩ := hIdealEq L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) hyuAux hc0
  rw [hdegAux] at hT2Impl
  simp only [hz] at hT2Impl
  rw [← derivativeEqRange hRenameEq] at hT2Impl
  have hDne : (derivative G).eval 1 ≠ 0 := by
    rw [differentiableAt33]
    exact mul_ne_zero (sub_ne_zero.2 hNeA.symm) hgd
  have hBaseMembership : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k hRenameEq hG1Aux hCoeffMemSubring).1.trans ?_
    gcongr
    exact hFLeM_2 L w (n + 1) d hnd
  have hjy : w (powerSeriesCoeff (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have hDerivativeEqPos : 0 < w ((derivative G).eval 1) := w.pos hDne
    have h1 : w ((derivative G).eval 1) * w (powerSeriesCoeff (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left hT2Impl, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (hBaseMembership k) (hTotalLePow k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hDerivativeEqPos
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * powerSeriesCoeff x =
      PowerSeries.coeff 0 a * powerSeriesCoeff a + PowerSeries.coeff 0 (x - a) * powerSeriesCoeff (x - a) := by
    rw [powerSeriesEq_13 (Or.inr hxu), powerSeriesEq_13 hau, powerSeriesEq_13 (Or.inr hyuAux),
      ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (powerSeriesCoeff x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 hALeB (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx hjy (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (powerSeriesCoeff x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (logBd5 hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M45215 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial Arithmetic.One
namespace ArithVariantsCond_11
section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqN [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hc : ∀ m, (derivativeAux n g).coeff m = ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (derivativeAux n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (derivativeAux n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have hdegAux : (derivativeAux n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdegAux, hn], hdegAux⟩
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqN_2 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 证明 g.coeff k ∈ rangeCoeff_2 m g。 -/ theorem coeffMemAdd_4 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ rangeCoeff_2 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
/-- 证明 s ∈ rangeCoeff_2 (n + 1) g。 -/ theorem sMemAdd_2 {n : ℕ} {g : R[X]} {s : R} (hs : s ∈ rangeCoeff_2 n (derivativeAux n g)) :
    s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append]
  exact Or.inl (Or.inr hs)
/-- 证明 s ∈ rangeCoeff_2 (n + 1) g。 -/ theorem sMemAdd {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩
end Ring
variable {L : Type} [Field L]
/-- 证明 P.coeff k = 0。 -/ theorem coeffEqZero_6 [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic) (hd : P.natDegree = m)
    (h : ∀ s ∈ rangeCoeff_2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeffMemAdd_4 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
/-- 给出 PowerSeries.coeff 1 s 的等价表达式。 -/ theorem ps9 {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * powerSeriesCoeff s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [powerSeriesCoeff]
    field_simp
/-- 化简左端为 PowerSeries.coeff 0 (p.eval s)。 -/ theorem powerSeriesEq_22 (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) = PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
    eval₂_at_apply]
/-- 给出 (derivative G).eval 1 的等价表达式。 -/ theorem derivativeEqRange (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
/-- 归纳得 w (∑ i ∈ s, f i) ≤ B。 -/ theorem sumLeCard_4 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ) (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
/-- 证明 w (m.factorial : L) = 1。 -/ theorem factorialEqOne_3 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ} (hmdImpl : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmdImpl
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k => IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]
end ArithVariantsCond_11
/-- 证明条件 ArithVariantsCond_11。 -/ theorem hunitPowerSeries : ArithVariantsCond_11 := by
  intro hCB hUInclusion hIdealEq hNCImpl scaleAux_5 L _ _ _ w d n hnd hna hdfImpl hB g hg hdegAux hS x hx hx0
  have hmdImpl := ArithVariantsCond_11.monicEqN hg hdegAux
  have hDerivativeEq_12 : PowerSeriesCoeffCond_2 w n (derivativeAux n g) :=
    fun s hs => hS s (ArithVariantsCond_11.sMemAdd_2 hs)
  have hunit : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := hdegAux ▸ hg.coeff_natDegree
  have hPowerSeriesDistinct_3 : PowerSeries.coeff 0 x ≠ 0 :=
    hUInclusion L g x hg (ArithVariantsCond_11.coeffEqZero_6 hg hdegAux hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, valuationAlgebraMap_5, hc, hcvImpl⟩ := scaleAux_5 L w n g x hg hdegAux hunit hx
  have hjaImpl : w (powerSeriesCoeff a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, powerSeriesCoeff]
    · exact hB _ hmdImpl.1 hmdImpl.2 hDerivativeEq_12 a (ha.resolve_left ha0) ha0
  have ha1Aux : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * powerSeriesCoeff a := by
    refine ArithVariantsCond_11.ps9 fun h0 => ?_
    by_contra ha0
    exact hUInclusion L _ a hmdImpl.1 (ArithVariantsCond_11.coeffEqZero_6 hmdImpl.1 hmdImpl.2 fun s hs => (hDerivativeEq_12 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy valuationAlgebraMap_5
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact hjaImpl
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (powerSeriesCoeff ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hknAux : k = n + 1
    · subst hknAux
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [powerSeriesCoeff]
    have hk' : k ≤ n := by omega
    by_cases hTotalLePow : (hasseDeriv k g).eval a = 0
    · rw [hTotalLePow]
      simp [powerSeriesCoeff]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (ArithVariantsCond_11.coeffMemAdd_4 g (by omega))).2
    · have hcmImpl := ArithVariantsCond_11.monicEqN_2 n k g
      exact hB _ hcmImpl.1 hcmImpl.2 (fun s hs => hS s (ArithVariantsCond_11.sMemAdd hk' hs)) _
        (hcvImpl ha0 k hk') hTotalLePow
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have htRank : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [ArithVariantsCond_11.powerSeriesEq_22, hx, map_zero]
  have hNeA : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨hG1Aux, differentiableAt33, hFinrankEqBy_11, hfarAux, hCoeffMemSubring⟩ := hNCImpl L w (g.map PowerSeries.constantCoeff) _ _ htRank hNeA
    fun b hb => by rw [hsub]; exact valuationAlgebraMap_5 b hb
  rw [hsub] at hG1Aux differentiableAt33 hfarAux hCoeffMemSubring
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = G.coeff k := by
    intro k
    rw [hCoeffMemSubring, hasseDeriv_map, ArithVariantsCond_11.powerSeriesEq_22]
  have hRenameEq : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [differentiableAt33]
    exact mul_ne_zero hy0 hFinrankEqBy_11
  have hfac : w ((n + 1).factorial : L) = 1 := ArithVariantsCond_11.factorialEqOne_3 w hna hnd hdfImpl
  have hzDImpl : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k hRenameEq hG1Aux hfarAux).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := hIdealEq L g a y hx hy0 hc
  rw [hdegAux] at hT
  simp only [hz] at hT
  rw [← ArithVariantsCond_11.derivativeEqRange G (n + 1) hRenameEq] at hT
  have hjy : w (powerSeriesCoeff y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * powerSeriesCoeff y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine ArithVariantsCond_11.sumLeCard_4 w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (powerSeriesCoeff ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (hzDImpl k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * powerSeriesCoeff y := ArithVariantsCond_11.ps9 fun h => absurd h hy0
  have hLogLeLx : powerSeriesCoeff (a + y) =
      (PowerSeries.coeff 0 a * powerSeriesCoeff a + PowerSeries.coeff 0 y * powerSeriesCoeff y) / PowerSeries.coeff 0 (a + y) := by
    rw [powerSeriesCoeff, map_add, ha1Aux, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos hPowerSeriesDistinct_3
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [hLogLeLx, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa hjaImpl (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy hjy (w.nonneg _) hxpos.le).trans (mul_one _).le
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M55912 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial Arithmetic.One
namespace ArithVariantsCond_5
variable {L : Type} [Field L]
/-- 证明 P.coeff k = 0。 -/ theorem coeffEqZero_6 {P : (PowerSeries L)[X]} {n : ℕ} (hP : P.Monic) (hd : P.natDegree = n + 1)
    (h : ∀ k ≤ n, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  rcases Nat.lt_trichotomy k (n + 1) with hk | rfl | hk
  · exact h k (by omega)
  · intro h0
    have h1 : P.coeff (n + 1) = 1 := by rw [← hd]; exact hP
    rw [h1, PowerSeries.coeff_zero_one] at h0
    exact absurd h0 one_ne_zero
  · intro _
    exact coeff_eq_zero_of_natDegree_lt (by omega)
/-- 给出 derivative g 的等价表达式。 -/ theorem laurentSeriesEqHahnSeries (n : ℕ) (g : (PowerSeries L)[X]) [CharZero L] :
    derivative g = C ((n : PowerSeries L) + 1) * derivativeAux n g := by
  ext k
  rw [coeff_C_mul, derivativeAux, Polynomial.coeff_smul, Algebra.smul_def, ← mul_assoc]
  have : ((n : PowerSeries L) + 1) * algebraMap ℚ (PowerSeries L) ((n + 1 : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries L)), ← map_one (algebraMap ℚ (PowerSeries L)), ← map_add, ← map_mul]
    congr 1
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  rw [this, one_mul]
variable [CharZero L]
/-- 证明所列各项首一多项式条件。 -/ theorem monicEqN {g : (PowerSeries L)[X]} {n : ℕ} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hn : ((n : PowerSeries L) + 1) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero n this
  have hc : ∀ k, g.coeff (k + 1) * ((k : PowerSeries L) + 1) =
      ((n : PowerSeries L) + 1) * (derivativeAux n g).coeff k := by
    intro k; rw [← coeff_derivative, laurentSeriesEqHahnSeries n g, coeff_C_mul]
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h0 : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hk)
    have := hc k
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hn
  have h1 : (derivativeAux n g).coeff n = 1 := by
    have := hc n
    rw [← hd, hg.coeff_natDegree, one_mul] at this
    exact (mul_eq_left₀ hn).mp this.symm
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩
/-- 证明 g.coeff k ∈ rangeCoeff_2 (n + 1) g。 -/ theorem coeffMemAdd_7 {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n) : g.coeff k ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨k, by omega, rfl⟩)
/-- 证明 s ∈ rangeCoeff_2 (n + 1) g。 -/ theorem sMemAdd_4 {g : (PowerSeries L)[X]} {n : ℕ} {s : PowerSeries L}
    (hs : s ∈ rangeCoeff_2 n (derivativeAux n g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append]
  exact Or.inl (Or.inr hs)
/-- 证明 s ∈ rangeCoeff_2 (n + 1) g。 -/ theorem sMemAdd_3 {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n) {s : PowerSeries L}
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩
end ArithVariantsCond_5
open ArithVariantsCond_5 in
/-- 证明条件 ArithVariantsCond_5。 -/ theorem hasseDerivEval : ArithVariantsCond_5 := by
  intro hS hC hU L _ _ _ w n g x hg hd hsym hx
  classical
  obtain ⟨hpmAux, hpd⟩ := monicEqN hg hd
  obtain ⟨b, hpb, -, -⟩ := hS L n (derivativeAux n g) hpmAux hpd
    (fun s hs => hsym s (sMemAdd_4 hs))
  have hcvImpl : ∀ k, aevalDerivative n k g = ∏ i, (X - C ((hasseDeriv k g).eval (b i))) := by
    intro k
    rw [aevalDerivative, hpb]
    exact hC _ n b _
  have hPowerSeriesEq_10 : ∀ k ≤ n, ∀ i, PowerSeries.coeff 0 ((hasseDeriv k g).eval (b i)) = 0 →
      (hasseDeriv k g).eval (b i) = 0 := by
    intro k hk i
    obtain ⟨e, he, he0, -⟩ := hS L n (aevalDerivative n k g) (Matrix.charpoly_monic _)
      (by rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      (fun s hs => hsym s (sMemAdd_3 hk hs))
    have oneLeExpExp : (aevalDerivative n k g).eval ((hasseDeriv k g).eval (b i)) = 0 := by
      rw [hcvImpl k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [he, eval_prod, Finset.prod_eq_zero_iff] at oneLeExpExp
    obtain ⟨j, -, hj⟩ := oneLeExpExp
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    rw [hj]
    exact he0 j
  obtain ⟨a, haS, hminAux⟩ := Finset.exists_min_image (insert 0 (Finset.univ.image b))
    (fun a => w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a)) ⟨0, Finset.mem_insert_self _ _⟩
  have ha : a = 0 ∨ ∃ j, b j = a := by simpa using haS
  have hmonAux : (taylor a g).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact hg
  have hzu : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0 := by
    intro k
    rw [← taylor_coeff]
    refine coeffEqZero_6 hmonAux (by rw [natDegree_taylor, hd]) (fun k hk => ?_) k
    rcases ha with rfl | ⟨j, rfl⟩
    · rw [taylor_zero]
      exact hsym _ (coeffMemAdd_7 hk)
    · rw [taylor_coeff]
      exact hPowerSeriesEq_10 k hk j
  refine ⟨a, ?_, ?_, ?_, ?_, hzu, ?_⟩
  · rcases ha with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [hpb, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · by_cases hxa : x - a = 0
    · exact Or.inl hxa
    · refine Or.inr (hU L (taylor a g) (x - a) hmonAux (fun k => by rw [taylor_coeff]; exact hzu k) ?_ hxa)
      rw [taylor_eval, sub_add_cancel, hx]
  · rw [map_sub]
    simpa using hminAux 0 (Finset.mem_insert_self _ _)
  · intro c hc
    have hderAux : derivative (g.map PowerSeries.constantCoeff) =
        C ((n : L) + 1) * ∏ i, (X - C (PowerSeries.constantCoeff (b i))) := by
      rw [derivative_map, laurentSeriesEqHahnSeries n g, hpb, Polynomial.map_mul, map_C, Polynomial.map_prod]
      simp
    rw [hderAux, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hc
    rcases hc with hc | ⟨i, -, hi⟩
    · exact absurd hc (Nat.cast_add_one_ne_zero n)
    · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      rw [map_sub, hi, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hminAux (b i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro ha0 k hk
    rcases ha with rfl | ⟨j, rfl⟩
    · exact absurd rfl ha0
    · rw [hcvImpl k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M11884 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
/-- 证明 w (n : L) ≤ 1。 -/ private lemma algebraMapLeOne_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
/-- 证明 1 ≤ w (n : L)。 -/ private lemma oneBound_77 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have hrootsAux_8 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at hrootsAux_8
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hrootsAux_8
    push_cast at h
    exact h
  have hInvLtOneOfOneLtEq : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hInvLtOneOfOneLtEq
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)
/-- 证明 w (r : L) ≤ 1。 -/ private lemma oneBound_23 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := oneBound_77 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (algebraMapLeOne_3 hw r.num).trans hden
/-- 排除 q ∣ (a + b).den。 -/ private lemma denDivisibility_4 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den) (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
/-- 排除 q ∣ (a * b).den。 -/ private lemma denDivisibility_5 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den) (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb
/-- 排除 q ∣ (e + k * f).den。 -/ private lemma denDivisibility_3 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine denDivisibility_4 hq he (denDivisibility_5 hq ?_ hf)
  simpa using hq.one_lt.ne'
/-- 证明 w (∑ i ∈ s, t i) < C。 -/ private lemma sumEqRange_2 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)
/-- 证明条件 CharZeroAbsValCond_2。 -/ theorem rangeHGdef : CharZeroAbsValCond_2 := by
  intro L _ _ w q N ρ j z padicAlgCl_2 e f hq hw hwq hρ hf hz0Aux hG hPowerSeriesBound hzkImpl heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with hGdef
  have hNeA : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) hNeA
  have hGcdB : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have hNatDegreeEqLtSuccIff : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := hzkImpl k₀ hNatDegreeEqLtSuccIff hGcdB
  have hMatrixEq_2 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (padicAlgCl_2 i - ρ * e i) + ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * padicAlgCl_2 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1), z i := by
    rw [hGdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [hz0Aux, mul_zero, sub_zero] at hsum
  have hkeyAux : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hkeyAux, w.map_neg]
    refine sumEqRange_2 hw ⟨0, by simp⟩ t fun i hi => ?_
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using hMatrixEq_2
    obtain ⟨heiImpl, hviImpl, hAlgOfSizeEq_3⟩ := hzkImpl i hiN hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (padicAlgCl_2 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos hAlgOfSizeEq_3) (hPowerSeriesBound i hiN)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases hvAux : e i + i * f = μ
      · simpa [hvAux] using hMatrixEq_2
      have hOneLtEq_3 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have hExpEqBy_6 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun hweqImpl => hvAux ?_
        rw [hviImpl, hv₀] at hweqImpl
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hOneLtEq_3).mp hweqImpl.le)
          ((Real.rpow_le_rpow_left_iff hOneLtEq_3).mp hweqImpl.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine oneBound_23 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine denDivisibility_4 hq (denDivisibility_3 hq i heiImpl hf) ?_
        rw [Rat.neg_den]
        exact denDivisibility_3 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact hExpEqBy_6
        _ ≤ w G := hPowerSeriesBound k₀ hNatDegreeEqLtSuccIff
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hMatrixEq_2).mp hlt
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M30103 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Finset
/-- 归纳得 w (∑ k ∈ s, t k) < M。 -/ private theorem sumLtM {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))
/-- 选取 a 等，使所列约束同时成立。 -/ private theorem existsRangeExistsMaxImage {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have hMatrixBound_9 : w (t N) ≤ w (t m) := hmax N (by simp)
  have hMPos : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) hMatrixBound_9
  have hm0 : t m ≠ 0 := fun h => by simp [h] at hMPos
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      sumLtM hna _ t hMPos fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have hrestA : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hrestA, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, injRingHom⟩ := key
  have hKNeIdeal : k ≠ m := ne_of_mem_erase hk
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have hk0Aux : t k ≠ 0 := fun h => by simp [h] at injRingHom; linarith
  rcases lt_or_gt_of_ne hKNeIdeal with h | h
  · exact ⟨k, m, h, hmN, hk0Aux, hm0, injRingHom⟩
  · exact ⟨m, k, h, hkN, hm0, hk0Aux, injRingHom.symm⟩
/-- 排除指定的商条件。 -/ private theorem denDivisibility_6 {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den) (hvAux : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) = Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact hvAux h
  · exact hn h
/-- 证明条件 AbsValPrimeCond_2。 -/ theorem posMulNeZero : AbsValPrimeCond_2 := by
  intro L _ w q N c e y hq hLogBd45 hna hy cardAux_126 hsum hvalAux
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, isIntAdj72, ha0, hb0Aux, heq⟩ :=
    existsRangeExistsMaxImage hna N (fun k => c k * y ^ k) (mul_ne_zero cardAux_126 (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul hb0Aux
  obtain ⟨hda, hwa⟩ := hvalAux a (by omega) hca
  obtain ⟨hdb, hwb⟩ := hvalAux (a + n + 1) isIntAdj72 hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), denDivisibility_6 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have hpowA : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a = ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), hpowA,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M25019 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial
namespace PowerSeriesMonicCond
variable {L : Type} [Field L]
/-- 给出 (c * y ^ e).order 的等价表达式。 -/ theorem orderEqMul {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0) (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2 ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl
end PowerSeriesMonicCond
open PowerSeriesMonicCond in
/-- 证明条件 PowerSeriesMonicCond。 -/ theorem hunitOrder : PowerSeriesMonicCond := by
  intro L _ P y hP hunit oneLeExpExp hy
  by_contra h0
  set m := y.order.toNat
  have hymImpl : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [hymImpl, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have hPowerSeriesDistinct : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := orderEqMul (hPowerSeriesDistinct k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) hymImpl k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk hNeA
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm hNeA)
      apply PowerSeries.coeff_of_lt_order
      rw [orderEqMul (hPowerSeriesDistinct k hk) hymImpl k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [oneLeExpExp, map_zero] at key
  exact key rfl
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M99352 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
namespace AbsValEvalCond
open Polynomial
variable {L : Type} [Field L]
/-- 给出 g.comp (C a + C t * X) 的等价表达式。 -/ theorem addEqTaylor (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring
/-- 给出 (g.comp (C a + C t * X)).coeff k 的等价表达式。 -/ theorem coeffEqHasseDeriv_2 (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [addEqTaylor, comp_C_mul_X_coeff, taylor_coeff]
/-- 化简左端为 t * (derivative g).eval (a + t * b)。 -/ theorem derivativeEq_7 (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]
/-- 给出 (g.comp (C a + C (x - a) * X)).eval 1 的等价表达式。 -/ theorem evalEq_136 (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]
end AbsValEvalCond
open Polynomial AbsValEvalCond in
/-- 证明条件 AbsValEvalCond。 -/ theorem subNeZeroPos : AbsValEvalCond := by
  intro L _ w g x a hx hax valuationAlgebraMap_5
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [evalEq_136, hx], ?_, ?_, ?_, coeffEqHasseDeriv_2 g a (x - a)⟩
  · rw [derivativeEq_7]
    congr 2
    ring
  · intro h
    have := valuationAlgebraMap_5 x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [derivativeEq_7] at hb
    have hcrit : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := valuationAlgebraMap_5 _ hcrit
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M29860 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
namespace CharZeroAbsValCond_4
variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
/-- 证明 w (m.factorial : L) 为正。 -/ theorem factorialPos_2 (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
omit [CharZero L] in
/-- 证明 w (d.factorial : L) ≤ w (m.factorial : L)。 -/ theorem factorialBound_22 (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (hmdImpl : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmdImpl
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)
/-- 证明 1 ≤ w (n : L)。 -/ theorem oneBound_122 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp
/-- 归纳得 1 ≤ w (m.factorial : L)。 -/ theorem oneLeFactorial_4 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (oneBound_122 w h k.succ_pos) ih
end CharZeroAbsValCond_4
open CharZeroAbsValCond_4 in
/-- 证明条件 CharZeroAbsValCond_4。 -/ theorem maxLeMaxLeRfl : CharZeroAbsValCond_4 := by
  intro L _ _ w m d hmdImpl
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (factorialPos_2 w d) (factorialBound_22 w h hmdImpl))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (oneLeFactorial_4 w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (oneLeFactorial_4 w h d))]
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M62446 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SymbolBound
open Polynomial Arithmetic.One
/-- 给出 g.eval (a + y) 的等价表达式。 -/ private lemma evalEqRange_3 {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]
/-- 给出 PowerSeries.coeff 1 (c * y ^ k) 的等价表达式。 -/ private lemma powerSeriesEq_17 {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * powerSeriesCoeff y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * powerSeriesCoeff c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [powerSeriesCoeff, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
/-- 证明条件 PowerSeriesEvalCond。 -/ theorem powerSeriesCoeff_2 : PowerSeriesEvalCond := by
  intro L _ g a y hg hy hc
  have hsum := evalEqRange_3 g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [powerSeriesEq_17 _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm
end Arithmetic.Variants.TowerComparisons.SymbolBound
end
end

/- P.M65824 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial
namespace ArithOneCond
variable {L : Type} [Field L] [CharZero L]
/-- 要求存在 a 使 g = ∏ i, (X - C (a i))。 -/ def PowerSeriesCoeffCond_5 (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
    ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j
omit [CharZero L] in
/-- 证明 r = 0。 -/ theorem rEqZero_2 {n : ℕ} {g : (PowerSeries L)[X]} (hg : PowerSeriesCoeffCond_5 n g) {r : PowerSeries L}
    (hr : g.eval r = 0) (h0 : PowerSeries.constantCoeff r = 0) : r = 0 := by
  obtain ⟨a, rfl, ha, -⟩ := hg
  rw [eval_prod, Finset.prod_eq_zero_iff] at hr
  obtain ⟨i, -, hi⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi] at h0 ⊢
  exact ha i (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
/-- 给出 C ((n : R) + 1) * derivativeAux n g 的等价表达式。 -/ theorem derivativeEq_5 {R : Type} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : R[X]) :
    C ((n : R) + 1) * derivativeAux n g = derivative g := by
  have h : C ((n : R) + 1) = algebraMap ℚ R[X] ((n : ℚ) + 1) := by
    rw [Polynomial.algebraMap_apply]; simp
  rw [h, ← Algebra.smul_def, derivativeAux, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
/-- 给出 (derivativeAux n g).coeff m 的等价表达式。 -/ theorem derivativeEqCoeff_4 {R : Type} [CommRing R] [Algebra ℚ R] (n m : ℕ) (g : R[X]) :
    (derivativeAux n g).coeff m = ((n + 1 : ℚ)⁻¹ * (m + 1)) • g.coeff (m + 1) := by
  rw [derivativeAux, Polynomial.coeff_smul, coeff_derivative, mul_smul]
  congr 1
  rw [Algebra.smul_def, mul_comm]
  simp
/-- 证明所列各项首一多项式条件。 -/ theorem derivativeEqN {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {n : ℕ} {g : R[X]}
    (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (derivativeAux n g).Monic ∧ (derivativeAux n g).natDegree = n := by
  have hle : (derivativeAux n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [derivativeEqCoeff_4, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
      smul_zero]
  have hn : (derivativeAux n g).coeff n = 1 := by
    rw [derivativeEqCoeff_4, ← hd, hg.coeff_natDegree, inv_mul_cancel₀ (by positivity), one_smul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hn, natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [hn])⟩
/-- 证明所列各项首一多项式条件。 -/ theorem aevalDerivativeEqN {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
/-- 证明 (hasseDeriv m p).eval α = 0。 -/ theorem hasseDerivEqZero {p : L[X]} {α : L} {m : ℕ} (hm : m < rootMultiplicity α p) :
    (hasseDeriv m p).eval α = 0 := by
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity hm
  rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast m.factorial_ne_zero)
/-- 选取满足所列约束的 j。 -/ theorem powerSeriesEq_14 {n : ℕ} {g : (PowerSeries L)[X]} {b : Fin n → PowerSeries L}
    (hb : derivativeAux n g = ∏ j, (X - C (b j))) {α : L}
    (hα : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α) :
    ∃ j, PowerSeries.constantCoeff (b j) = α := by
  rw [derivative_map, ← derivativeEq_5, hb, IsRoot.def, eval_map, eval₂_mul, eval₂_finsetProd,
    mul_eq_zero, Finset.prod_eq_zero_iff] at hα
  rcases hα with h | ⟨j, -, hj⟩
  · have h' : (n : L) + 1 = 0 := by simpa using h
    exact absurd h' (Nat.cast_add_one_ne_zero n)
  · rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
/-- 化简左端为 0。 -/ theorem aevalDerivativeEqZero (hC : IsDomainAevalCond) {n : ℕ} (k : ℕ) {g : (PowerSeries L)[X]}
    {b : Fin n → PowerSeries L} (hb : derivativeAux n g = ∏ j, (X - C (b j))) (j : Fin n) :
    (aevalDerivative n k g).eval ((hasseDeriv k g).eval (b j)) = 0 := by
  rw [aevalDerivative, hb, hC (PowerSeries L) n b (hasseDeriv k g), eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
/-- 证明所列各项多项式取值条件。 -/ theorem sEqZero_2 (n : ℕ) (g : (PowerSeries L)[X])
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) :
    (∀ i ≤ n, PowerSeries.coeff 0 (g.coeff i) = 0 → g.coeff i = 0) ∧
      (∀ s ∈ rangeCoeff_2 n (derivativeAux n g), PowerSeries.coeff 0 s = 0 → s = 0) ∧
      ∀ k ≤ n, ∀ s ∈ rangeCoeff_2 n (aevalDerivative n k g), PowerSeries.coeff 0 s = 0 → s = 0 := by
  rw [rangeCoeff_2] at hs
  refine ⟨fun i hi => hs _ ?_, fun s h => hs s ?_, fun k hk s h => hs s ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩)
/-- 选取满足所列整除条件的 β。 -/ theorem exliftA (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) {α : L}
    (hα : (g.map PowerSeries.constantCoeff).IsRoot α) :
    ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ rootMultiplicity α (g.map PowerSeries.constantCoeff) ∣ g := by
  obtain ⟨-, hsdImpl, hscAux⟩ := sEqZero_2 n g hs
  have hNeA : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  by_cases hderAux : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α
  · obtain ⟨hm, hmdImpl⟩ := derivativeEqN hg hd
    obtain ⟨b, hb, -, -⟩ := ih _ hm hmdImpl hsdImpl
    obtain ⟨j, hj⟩ := powerSeriesEq_14 hb hderAux
    refine ⟨b j, hj, (le_rootMultiplicity_iff hg.ne_zero).mp ?_⟩
    have hμ : rootMultiplicity α (g.map PowerSeries.constantCoeff) ≤ n + 1 := by
      classical
      rw [← count_roots, ← hd, ← hg.natDegree_map PowerSeries.constantCoeff]
      exact (Multiset.count_le_card _ _).trans (card_roots' _)
    obtain ⟨m, hm'⟩ : ∃ m, rootMultiplicity α (g.map PowerSeries.constantCoeff) = m + 1 :=
      ⟨_ - 1, (Nat.succ_pred_eq_of_pos ((rootMultiplicity_pos hNeA).mpr hα)).symm⟩
    rw [hm', Nat.succ_le_iff]
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hg.ne_zero (fun i hi => ?_)
      (mem_nonZeroDivisors_of_ne_zero ?_)
    · have hc : (hasseDeriv i g).eval (b j) = 0 := by
        obtain ⟨hcmImpl, hcd⟩ := aevalDerivativeEqN n i g
        refine rEqZero_2 (ih _ hcmImpl hcd (hscAux i (by omega))) (aevalDerivativeEqZero hC i hb j) ?_
        rw [← eval₂_hom, ← eval_map, ← hasseDeriv_map, hj]
        exact hasseDerivEqZero (by omega)
      rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, hc, smul_zero]
    · intro h
      have h' := congrArg PowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at h'
      exact m.factorial_ne_zero (by exact_mod_cast h')
  · obtain ⟨η, hη, hUnivEqInf'Le⟩ := hS L g α hα hderAux
    refine ⟨η, hUnivEqInf'Le, (pow_dvd_pow _ ?_).trans (by rw [pow_one]; exact dvd_iff_isRoot.mpr hη)⟩
    exact not_lt.mp fun h => hderAux ((one_lt_rootMultiplicity_iff_isRoot hNeA).mp h).2
omit [CharZero L] in
/-- 给出 g 的等价表达式。 -/ theorem gEqPowerSeries [IsAlgClosed L] [DecidableEq L] {g : (PowerSeries L)[X]} (hg : g.Monic)
    (β : L → PowerSeries L)
    (hβ : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, PowerSeries.constantCoeff (β α) = α ∧
      (X - C (β α)) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g) :
    g = (((g.map PowerSeries.constantCoeff).roots.map β).map fun r => X - C r).prod := by
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r) hg ?_ ?_
  · rw [Multiset.map_map, Finset.prod_multiset_map_count]
    refine Finset.prod_dvd_of_coprime (fun α hα α' hα' hNeA => ?_)
      fun α hα => (hβ α (Multiset.mem_toFinset.mp hα)).2
    simp only [Function.onFun, Function.comp_apply]
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, (hβ α (Multiset.mem_toFinset.mp hα)).1,
      (hβ α' (Multiset.mem_toFinset.mp hα')).1]
    exact (sub_ne_zero.mpr hNeA).isUnit
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree,
      hg.natDegree_map]
omit [CharZero L] in
/-- 选取满足所列约束的 a。 -/ theorem subE9 (M : Multiset (PowerSeries L)) {m : ℕ} (hm : M.card = m) :
    ∃ a : Fin m → PowerSeries L, (M.map fun r => X - C r).prod = ∏ i, (X - C (a i)) ∧ ∀ i, a i ∈ M := by
  obtain ⟨l, rfl⟩ : ∃ l : List (PowerSeries L), (l : Multiset (PowerSeries L)) = M :=
    ⟨M.toList, Multiset.coe_toList M⟩
  have hl : l.length = m := by simpa using hm
  subst hl
  refine ⟨fun i => l[i], ?_, fun i => Multiset.mem_coe.mpr (List.getElem_mem _)⟩
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l fun r => X - C r).symm
/-- 证明条件 PowerSeriesCoeffCond_5 (n + 1) g。 -/ theorem powerSeriesConstantCoeff [IsAlgClosed L] (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) : PowerSeriesCoeffCond_5 (n + 1) g := by
  classical
  have hNeA : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  have hlift : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g := fun α hα => by
    rw [count_roots]
    exact exliftA hS hC ih hg hd hs ((mem_roots hNeA).mp hα)
  choose! β hβ using hlift
  have hprodA := gEqPowerSeries hg β hβ
  have hcard : ((g.map PowerSeries.constantCoeff).roots.map β).card = n + 1 := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hg.natDegree_map, hd]
  obtain ⟨a, ha, hmem⟩ := subE9 _ hcard
  have oneLeExpExp : ∀ i, ∃ α ∈ (g.map PowerSeries.constantCoeff).roots,
      β α = a i ∧ PowerSeries.constantCoeff (a i) = α := fun i => by
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.mp (hmem i)
    exact ⟨α, hα, h, h ▸ (hβ α hα).1⟩
  refine ⟨a, hprodA.trans ha, fun i h0 => ?_, fun i j hij => ?_⟩
  · obtain ⟨α, hα, hβα, hα0⟩ := oneLeExpExp i
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0] at h0
    subst h0
    have hc0 : g.coeff 0 = 0 := by
      refine (sEqZero_2 n g hs).1 0 (Nat.zero_le n) ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_map, coeff_zero_eq_eval_zero]
      exact (mem_roots hNeA).mp hα
    have hg0 : g.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hc0]
    rw [hprodA, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hg0
    simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero,
      Multiset.mem_map] at hg0
    obtain ⟨α', hα', h'⟩ := hg0
    have h0Aux : α' = 0 := by rw [← (hβ α' hα').1, h', map_zero]
    rw [← hβα, ← h0Aux, h']
  · obtain ⟨α, -, hβα, hα⟩ := oneLeExpExp i
    obtain ⟨α', -, hPowerSeries_12, hα'⟩ := oneLeExpExp j
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα,
      hα'] at hij
    rw [← hβα, ← hPowerSeries_12, hij]
/-- 归纳得条件 PowerSeriesCoeffCond_5 n g。 -/ theorem powerSeriesMonic [IsAlgClosed L] (hS : PolyPowerSeriesCond) (hC : IsDomainAevalCond) (n : ℕ) :
    ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) → PowerSeriesCoeffCond_5 n g := by
  induction n with
  | zero =>
    intro g hg hd _
    refine ⟨Fin.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [eq_one_of_monic_natDegree_zero hg hd, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih => exact fun g hg hd hs => powerSeriesConstantCoeff hS hC ih hg hd hs
end ArithOneCond
/-- 证明条件 ArithOneCond。 -/ theorem powerSeries_10 : ArithOneCond := fun hS hC _ _ _ _ n g hg hd hs =>
  ArithOneCond.powerSeriesMonic hS hC n g hg hd hs
end Arithmetic.One
end
end

/- P.M32701 -/
section
noncomputable section
namespace Arithmetic.One
open Polynomial
variable {R : Type} [CommRing R]
/-- 区分条件成立与否，分段定义 arithmeticOne_6。 -/ private def arithmeticOne_6 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0
/-- 用有限积定义 rangeAux_56。 -/ private def rangeAux_56 {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (arithmeticOne_6 a i))
/-- 给出 rangeAux_56 a (k + 1) 的等价表达式。 -/ private theorem rangeEq_75 {n : ℕ} (a : Fin n → R) (k : ℕ) :
    rangeAux_56 a (k + 1) = rangeAux_56 a k * (X - C (arithmeticOne_6 a k)) :=
  Finset.prod_range_succ _ _
/-- 证明首项系数为一。 -/ private theorem rangeMonic {n : ℕ} (a : Fin n → R) (k : ℕ) : (rangeAux_56 a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
/-- 证明 (rangeAux_56 a k).natDegree = k。 -/ private theorem rangeEqK [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (rangeAux_56 a k).natDegree = k := by
  rw [rangeAux_56, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp
/-- 证明 rangeAux_56 a n = ∏ i, (X - C (a i))。 -/ private theorem rangeEqProd {n : ℕ} (a : Fin n → R) : rangeAux_56 a n = ∏ i, (X - C (a i)) := by
  rw [rangeAux_56, ← Fin.prod_univ_eq_prod_range]
  simp [arithmeticOne_6]
/-- 用系数定义 matrixAux_430。 -/ private def matrixAux_430 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (rangeAux_56 a k).coeff i
/-- 用矩阵定义 matrixAux_458。 -/ private def matrixAux_458 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0
/-- 证明 (matrixAux_430 a) 可逆。 -/ private theorem isUnitMatrix_5 [Nontrivial R] {n : ℕ} (a : Fin n → R) : IsUnit (matrixAux_430 a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => rangeAux_56 a k)
    fun k => (rangeEqK a k).le
  rw [Matrix.isUnit_iff_isUnit_det, matrixAux_430, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (rangeAux_56 a k).coeff k = 1 := fun k => by
    have := (rangeMonic a k).coeff_natDegree
    rwa [rangeEqK] at this
  simp [hd]
/-- 给出有限和的等价表达式。 -/ private theorem coeffEq_93 {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, matrixNatDegree n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [matrixNatDegree, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have hNeA : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [hNeA, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp
/-- 化简左端为 matrixAux_430 a * matrixAux_458 a。 -/ private theorem matrixEq_506 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    matrixNatDegree n (∏ i, (X - C (a i))) * matrixAux_430 a = matrixAux_430 a * matrixAux_458 a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixAux_430, Matrix.of_apply]
  rw [coeffEq_93]
  have hsplit : ∀ j : Fin n, (rangeAux_56 a j).coeff i * matrixAux_458 a j k =
      (if j = k then (rangeAux_56 a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (rangeAux_56 a j).coeff i else 0) := fun j => by
    simp only [matrixAux_458, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : arithmeticOne_6 a k = a k := by simp [arithmeticOne_6]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (rangeEq_75 a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← rangeEqProd, mul_comm (rangeAux_56 a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (rangeAux_56 a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [rangeEqK]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (rangeAux_56 a k).coeff    (n - 1) = 1 := by
      have := (rangeMonic a k).coeff_natDegree
      rw [rangeEqK] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (rangeAux_56 a) hn, hsucc]; ring
/-- 证明 (A * B) i i = A i i * B i i。 -/ private theorem mulEq_439 {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp
/-- 归纳得所列各项多项式取值条件。 -/ private theorem aevalEqEval_19 {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [mulEq_439 ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩
/-- 归纳得 aeval M h * P = P * aeval L h。 -/ private theorem aevalEq_186 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]
/-- 证明条件 IsDomainAevalCond。 -/ theorem matrixIsLowerTriangular : IsDomainAevalCond := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := isUnitMatrix_5 a
  have hL : (matrixAux_458 a).IsLowerTriangular := fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have hEquivEqBy_2 : j < k := hjk
    have h1 : j ≠ k := hEquivEqBy_2.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := hEquivEqBy_2; omega
    simp [matrixAux_458, h1, h2]
  have hconj : aeval (matrixNatDegree n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (matrixAux_458 a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aevalEq_186 (matrixEq_506 a) h, ← hU, ← Matrix.coe_units_inv, mul_assoc,
      Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrixAux_458 a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aevalEqEval_19 hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aevalEqEval_19 hL h).2]
  simp [matrixAux_458]
end Arithmetic.One
end
end

end
