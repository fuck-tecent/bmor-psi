import Mathlib
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders4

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

/-! 在正特征下利用权与次数逐步消元。将维特向量的运算写成多项式。用增长函数约束多项式的次数和系数。 -/

/- P.M34892 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial
/-- 要求存在 p 等，使所列约束同时成立。 -/ def NumFieldMvPolyCond_109 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, intHt (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, CharZeroH k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, CharZeroH k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intHt (eval z (u j f)) ≤ k * J) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (intHt (eval z (u j f)) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ResGeo.PFC p) n k (fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z) F = 0
/-- 估计 null p K n k r τ γ U j 的上界。 -/ theorem nullBound_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, smDep p (fun _ : ν => n) K 1 k ≤ smDep p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, smDep p (fun _ : ι => n) K τ x ≤ smDep p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine depIffSupp.2 fun a ha => ?_
    have e : idlEqP p (fun l => τ l / c) a = idlEqP p τ a / c := by
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (depIffSupp.1 h a ha) hc.le
  have rel : sm15 p K n k r ≤ sm15 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))
/-- 证明条件 NumFieldMvPolyCond_109。 -/ theorem oneLeCastCastNonneg_2 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q : ℕ} (hk : 0 < k)
    (h : IntegerPrimeVanishingCriterion ι κ φ n s (4 * k ^ 2) J₀ Q) : NumFieldMvPolyCond_109 ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M hJA hz hρ hu hM hMJ
  have k1A : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hc : (0 : ℝ) < 4 * k := by positivity
  have J0A : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJA
  have hkkImpl : k ≤ 4 * k ^ 2 := by nlinarith
  have hJJ : J ≤ 4 * k * J := by nlinarith
  have castNonnegDivNonneg : ∀ {F : MvPolynomial ι ℤ}, CharZeroH k Q J F → CharZeroH (4 * k ^ 2) Q (4 * k * J) F := fun hF =>
    ⟨hF.1.trans hkkImpl, fun a => (hF.2 a).trans hJJ⟩
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ := h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M
    (hJA.trans hJJ)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨castNonnegDivNonneg (hρ i).1, (hρ i).2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨fun f => ⟨castNonnegDivNonneg (h₁ f).1, (h₁ f).2.1.trans hkkImpl, (h₁ f).2.2.1, by linarith [(h₁ f).2.2.2]⟩, h₂,
        div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
        push_cast
        field_simp
      have e₂ : ∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / (4 * k * J)) =
          (∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun f _ => by rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (hMJ.trans (mul_le_mul (Nat.cast_le.2 hkkImpl) hJJ J0A (Nat.cast_nonneg _)))
  exact ⟨p, hp, hPDvdM, hkkImpl.trans_lt hkp, fun F hF' => hF F (nullBound_2 p _ n hkkImpl hc _ τ γ _ s hF')⟩
end Arithmetic.submoduleMatrix.Core
end
end

/- P.M94055 -/
section
open scoped BigOperators
namespace Arithmetic.submoduleMatrix.Core
/-- 规定 μ = 0。 -/ def ArithSubmodMatrixCond_5 {ι : Type} [Fintype ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ) : Prop :=
  ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → (∀ v ∈ Λ, (U : ℤ) ∣ ∑ i, μ i * v i) → μ = 0
/-- 要求存在满足所列约束的 v。 -/ def AddSubgroupCardCond_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ), 0 < U → 0 < B → (∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) →
    ArithSubmodMatrixCond_5 Λ U B → ∀ c : ι → ℝ, ∃ v ∈ Λ, ∀ i, |(v i : ℝ) - U * c i| ≤ U * (√(Fintype.card ι / B) / 2)
/-- 要求存在满足所列约束的 v。 -/ def AddSubgroupMatrixCond_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Λ : AddSubgroup (ι → ℤ)) (U B : ℕ), 0 < U → 0 < B →
    (∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) → ArithSubmodMatrixCond_5 Λ U B →
    ∃ v : ι → ι → ℤ, (∀ b, v b ∈ Λ) ∧ (Matrix.of v).det ≠ 0 ∧
      ∀ b i, |(v b i : ℝ)| ≤ U * ((Fintype.card ι + 1) * √(Fintype.card ι / B))
/-- 要求存在 t 等，使所列约束同时成立。 -/ def NumFieldLogCond_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → ℤ) (U B : ℕ), 0 < B → B * ∑ i, |y i| < U →
    (∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) →
    ∃ (t : ι → ℕ) (w : ι → ι → ℤ), (∀ b, t b < U) ∧ (Matrix.of fun b i => t b * y i + U * w b i).det ≠ 0 ∧
      (∀ b i, |((t b * y i + U * w b i : ℤ) : ℝ)| ≤ U * ((Fintype.card ι + 1) * √(Fintype.card ι / B))) ∧
      ∀ b i, |w b i| ≤ |y i| + (Fintype.card ι + 1) ^ 2
/-- 规定条件 AddSubgroupMatrixCond_5。 -/ def ArithSubmodMatrixCond_16 : Prop := AddSubgroupCardCond_2 → AddSubgroupMatrixCond_5
/-- 规定条件 NumFieldLogCond_5。 -/ def ArithSubmodMatrixCond_25 : Prop := AddSubgroupMatrixCond_5 → NumFieldLogCond_5
end Arithmetic.submoduleMatrix.Core
end

/- P.M99496 -/
section
open Complex Finset
open scoped Real
open Arithmetic.submoduleMatrix.Core
namespace Arithmetic.submoduleMatrix.ModelSubmodCond
variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}
open scoped Classical in
/-- 由 piFinset 构造 piFinsetIco。 -/ noncomputable def piFinsetIco (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) U).filter (· ∈ Λ)
/-- 证明两组条件等价。 -/ theorem iffMemPiFinset {v : ι → ℤ} :
    v ∈ piFinsetIco Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [piFinsetIco, Fintype.mem_piFinset]
/-- 用和定义 arithmeticSubmodMatrix_62。 -/ def arithmeticSubmodMatrix_62 (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U
omit [Fintype ι] in
/-- 给出 arithmeticSubmodMatrix_62 U w v 的等价表达式。 -/ theorem addEq_444 (U : ℕ) (w v : ι → ℤ) :
    arithmeticSubmodMatrix_62 U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [arithmeticSubmodMatrix_62, Int.emod_def]
/-- 证明左端属于 piFinsetIco Λ U。 -/ theorem hUEmodNonnegMem (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ} (hw : w ∈ Λ)
    (hvAux : v ∈ piFinsetIco Λ U) : arithmeticSubmodMatrix_62 U w v ∈ piFinsetIco Λ U := by
  rw [iffMemPiFinset] at hvAux ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [addEq_444]
  exact Λ.sub_mem (Λ.add_mem hvAux.2 hw) (hΛ _)
/-- 化简左端为 v。 -/ theorem vEq_79 {w v : ι → ℤ} (hvAux : v ∈ piFinsetIco Λ U) :
    arithmeticSubmodMatrix_62 U (-w) (arithmeticSubmodMatrix_62 U w v) = v := by
  rw [iffMemPiFinset] at hvAux
  funext i
  simp only [arithmeticSubmodMatrix_62, Pi.neg_apply]
  rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt (hvAux.1 i).1 (hvAux.1 i).2]
/-- 化简左端为 v。 -/ theorem vEq_62 {w v : ι → ℤ} (hvAux : v ∈ piFinsetIco Λ U) :
    arithmeticSubmodMatrix_62 U w (arithmeticSubmodMatrix_62 U (-w) v) = v := by
  rw [iffMemPiFinset] at hvAux
  funext i
  simp only [arithmeticSubmodMatrix_62, Pi.neg_apply]
  rw [Int.emod_add_emod, neg_add_cancel_right, Int.emod_eq_of_lt (hvAux.1 i).1 (hvAux.1 i).2]
/-- 取值为 Complex.exp (2 * π * I * n / U)。 -/ noncomputable def expAux_96 (U : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * π * I * n / U)
/-- 给出 expAux_96 U (a + b) 的等价表达式。 -/ theorem expEq_133 (U : ℕ) (a b : ℤ) : expAux_96 U (a + b) = expAux_96 U a * expAux_96 U b := by
  simp only [expAux_96, ← Complex.exp_add]
  congr 1
  push_cast
  ring
/-- 证明 expAux_96 U (a - U * q) = expAux_96 U a。 -/ theorem expEq_77 (hU : U ≠ 0) (a q : ℤ) : expAux_96 U (a - U * q) = expAux_96 U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [expAux_96, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, expAux_96]
/-- 证明 (U : ℤ) ∣ m。 -/ theorem mDivisibility_5 (hU : U ≠ 0) {m : ℤ} (h : expAux_96 U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    have := (mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero
    linear_combination this
  have h4 : m = n * U := by exact_mod_cast h3
  exact ⟨n, by rw [h4, mul_comm]⟩
/-- 化简左端为 0。 -/ theorem expEqZero (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (μ w : ι → ℤ)
    (hw : w ∈ Λ) (finsuppWeight_36 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ piFinsetIco Λ U, expAux_96 U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ piFinsetIco Λ U, expAux_96 U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ piFinsetIco Λ U, expAux_96 U (∑ i, μ i * arithmeticSubmodMatrix_62 U w v i) = S :=
    Finset.sum_nbij' (arithmeticSubmodMatrix_62 U w) (arithmeticSubmodMatrix_62 U (-w)) (fun v hvAux => hUEmodNonnegMem hU hΛ hw hvAux)
      (fun v hvAux => hUEmodNonnegMem hU hΛ (neg_mem hw) hvAux) (fun v hvAux => vEq_79 hvAux)
      (fun v hvAux => vEq_62 hvAux) (fun v _ => rfl)
  have hshift : S = expAux_96 U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * arithmeticSubmodMatrix_62 U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [addEq_444, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, expEq_77 hU.ne', expEq_133, mul_comm]
  have hNeA : expAux_96 U (∑ i, μ i * w i) ≠ 1 := fun h => finsuppWeight_36 (mDivisibility_5 hU.ne' h)
  have h0 : (1 - expAux_96 U (∑ i, μ i * w i)) * S = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hNeA))
/-- 用商定义 icc_9。 -/ noncomputable def icc_9 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  Complex.exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)
/-- 给出 ∏ i, icc_9 U c v i ^ μ i 的等价表达式。 -/ theorem iccEqExp (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, icc_9 U c v i ^ μ i
      = expAux_96 U (∑ i, μ i * v i) * Complex.exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [icc_9, ← Complex.exp_int_mul, ← Complex.exp_sum, expAux_96, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
/-- 证明关于基数的条件。 -/ theorem iccEqCard_4 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : ArithSubmodMatrixCond_5 Λ U B) (c : ι → ℝ) (μ : ι → ℤ) (hμ : ∀ i, |μ i| ≤ B) :
    ∑ v ∈ piFinsetIco Λ U, ∏ i, icc_9 U c v i ^ μ i
      = if μ = 0 then ((piFinsetIco Λ U).card : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, μ i * w i := by
      by_contra hcon
      push Not at hcon
      exact h (hSpanGtWithLp μ hμ hcon)
    simp only [iccEqExp, ← Finset.sum_mul, expEqZero hU hΛ μ w hw hnd, zero_mul]
/-- 证明关于基数的条件。 -/ theorem iccEqCard {α : Type} (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : ArithSubmodMatrixCond_5 Λ U B) (c : ι → ℝ) (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ)
    (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ piFinsetIco Λ U, ∏ i, ∑ p ∈ T i, a i p * icc_9 U c v i ^ d p
      = (piFinsetIco Λ U).card * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  have h := iccEqCard_4 hU hΛ hSpanGtWithLp c (fun i => d (x i)) hx'
  rw [h, Finset.prod_ite_zero]
  have hiff : ((fun i => d (x i)) = 0) ↔ ∀ i ∈ Finset.univ, d (x i) = 0 := by
    simp [funext_iff]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring
omit [Fintype ι] in
/-- 给出 (starRingEnd ℂ) (icc_9 U c v i) 的等价表达式。 -/ theorem starRingEndEqIcc (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (icc_9 U c v i) = (icc_9 U c v i)⁻¹ := by
  rw [icc_9, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]
omit [Fintype ι] in
/-- 证明 icc_9 U c v i 非零。 -/ theorem iccNeZero (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : icc_9 U c v i ≠ 0 :=
  Complex.exp_ne_zero _
/-- 取值为 p.1 - p.2。 -/ def arithmeticSubmodMatrix_61 (p : ℕ × ℕ) : ℤ := p.1 - p.2
/-- 证明 |arithmeticSubmodMatrix_61 p| ≤ B。 -/ theorem bBound_22 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B) : |arithmeticSubmodMatrix_61 p| ≤ B := by
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [arithmeticSubmodMatrix_61]
  exact abs_le.mpr ⟨by omega, by omega⟩
/-- 证明含有限和的等式。 -/ theorem normSqEqRange {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ arithmeticSubmodMatrix_61 p := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, arithmeticSubmodMatrix_61, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
/-- 化简左端为 B。 -/ theorem rangeEqB (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if arithmeticSubmodMatrix_61 p = 0 then (1 : ℂ) else 0) = B := by
  rw [Finset.sum_product, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
  · simp
  · intro k hk
    simp [arithmeticSubmodMatrix_61, sub_eq_zero, Finset.sum_ite_eq, hk]
/-- 取值为 {(0, 0), (B, 0), (0, B)}。 -/ def arithmeticSubmodMatrix_64 (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}
/-- 区分条件成立与否，分段定义 arithmeticSubmodMatrix_65。 -/ def arithmeticSubmodMatrix_65 (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1
/-- 证明 |arithmeticSubmodMatrix_61 p| ≤ B。 -/ theorem memInsertMemSingleton_2 {p : ℕ × ℕ} (hp : p ∈ arithmeticSubmodMatrix_64 B) :
    |arithmeticSubmodMatrix_61 p| ≤ B := by
  simp only [arithmeticSubmodMatrix_64, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [arithmeticSubmodMatrix_61]
/-- 化简左端为 2 - w ^ B - w⁻¹ ^ B。 -/ theorem sumEqPow_19 (hB : 0 < B) (w : ℂ) :
    ∑ p ∈ arithmeticSubmodMatrix_64 B, arithmeticSubmodMatrix_65 p * w ^ arithmeticSubmodMatrix_61 p = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [arithmeticSubmodMatrix_64, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [arithmeticSubmodMatrix_65, arithmeticSubmodMatrix_61, hB.ne', zpow_neg, zpow_natCast, inv_pow]
  ring
/-- 化简左端为 2。 -/ theorem sumEq_244 (hB : 0 < B) :
    (∑ p ∈ arithmeticSubmodMatrix_64 B, if arithmeticSubmodMatrix_61 p = 0 then arithmeticSubmodMatrix_65 p else 0) = 2 := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [arithmeticSubmodMatrix_64, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [arithmeticSubmodMatrix_65, arithmeticSubmodMatrix_61, hB.ne']
/-- 化简左端为 2 - w ^ B - w⁻¹ ^ B。 -/ theorem normSqEqPow {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ) = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    have := geom_sum_mul w B
    linear_combination -this
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← Complex.normSq_mul, h1, ← Complex.mul_conj, map_sub, map_one, map_pow, hw]
  linear_combination h2
/-- 给出有限和的等价表达式。 -/ theorem normSqEqCard (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (hSpanGtWithLp : ArithSubmodMatrixCond_5 Λ U B)
    (c : ι → ℝ) :
    ∑ v ∈ piFinsetIco Λ U, ∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)
      = (piFinsetIco Λ U).card * (B : ℝ) ^ Fintype.card ι := by
  have h := iccEqCard hU hΛ hSpanGtWithLp c (fun _ => range B ×ˢ range B) (fun _ _ => (1 : ℂ))
    arithmeticSubmodMatrix_61 (fun _ _ hp => bBound_22 hp)
  simp only [one_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod,
    normSqEqRange (starRingEndEqIcc U c _ _) (iccNeZero U c _ _)]
  rw [h, rangeEqB, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl
/-- 给出有限和的等价表达式。 -/ theorem normSqEqCard_2 (hU : 0 < U) (hB : 0 < B) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : ArithSubmodMatrixCond_5 Λ U B) (c : ι → ℝ) (j : ι) [DecidableEq ι] :
    ∑ v ∈ piFinsetIco Λ U,
        (∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) * normSq (1 - icc_9 U c v j)
      = (piFinsetIco Λ U).card * ∏ i, (if i = j then (2 : ℝ) else B) := by
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then arithmeticSubmodMatrix_64 B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then arithmeticSubmodMatrix_65 p else 1
  have hd : ∀ i, ∀ p ∈ T i, |arithmeticSubmodMatrix_61 p| ≤ B := by
    intro i p hp
    by_cases hij : i = j
    · simp only [T, hij, ↓reduceIte] at hp
      exact memInsertMemSingleton_2 hp
    · simp only [T, hij, ↓reduceIte] at hp
      exact bBound_22 hp
  have h := iccEqCard hU hΛ hSpanGtWithLp c T a arithmeticSubmodMatrix_61 hd
  have split : ∀ v, (∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) * normSq (1 - icc_9 U c v j)
      = ∏ i, (if i = j then normSq (∑ k ∈ range B, icc_9 U c v i ^ k) * normSq (1 - icc_9 U c v i)
          else normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) := by
    intro v
    have e : ∏ i, (if i = j then normSq (1 - icc_9 U c v i) else 1) = normSq (1 - icc_9 U c v j) := by
      simp
    rw [← e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have factor : ∀ v i, (((if i = j then normSq (∑ k ∈ range B, icc_9 U c v i ^ k) * normSq (1 - icc_9 U c v i)
          else normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) : ℝ) : ℂ)
        = ∑ p ∈ T i, a i p * icc_9 U c v i ^ arithmeticSubmodMatrix_61 p := by
    intro v i
    by_cases hij : i = j
    · simp only [T, a, hij, ↓reduceIte]
      rw [normSqEqPow (starRingEndEqIcc U c _ _) (iccNeZero U c _ _),
        sumEqPow_19 hB]
    · simp only [T, a, hij, ↓reduceIte, one_mul]
      exact normSqEqRange (starRingEndEqIcc U c _ _) (iccNeZero U c _ _) B
  apply Complex.ofReal_injective
  simp_rw [split]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, factor]
  rw [h, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · simp only [T, a, hij, ↓reduceIte]
    rw [sumEq_244 hB]
    norm_num
  · simp only [T, a, hij, ↓reduceIte]
    rw [rangeEqB]
    norm_num
/-- 估计 16 * (t - round t) ^ 2 的上界。 -/ theorem roundLeNormSq (t : ℝ) :
    16 * (t - round t) ^ 2 ≤ normSq (1 - Complex.exp (↑(2 * π * t) * I)) := by
  have hs : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hnorm : normSq (1 - Complex.exp (↑(2 * π * t) * I)) = 2 - 2 * Real.cos (2 * π * t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * t)
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * π * (t - round t)) := by
    have e : 2 * π * t = 2 * π * (t - round t) + ((round t : ℤ) : ℝ) * (2 * π) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  have hCosEqSin : Real.cos (2 * π * (t - round t)) = 1 - 2 * Real.sin (π * (t - round t)) ^ 2 := by
    rw [show 2 * π * (t - round t) = 2 * (π * (t - round t)) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (t - round t))
  have hsq : Real.sin (π * (t - round t)) ^ 2 = Real.sin (π * |t - round t|) ^ 2 := by
    rcases abs_choice (t - round t) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have hRoundEqBy : 2 * |t - round t| ≤ Real.sin (π * |t - round t|) := by
    have h1 := Real.mul_le_sin (x := π * |t - round t|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_nonneg (t - round t)])
    have h2 : 2 / π * (π * |t - round t|) = 2 * |t - round t| := by
      field_simp
    linarith
  have h0 : 0 ≤ 2 * |t - round t| := by positivity
  rw [hnorm, hcos, hCosEqSin, hsq]
  nlinarith [mul_le_mul hRoundEqBy hRoundEqBy h0 (h0.trans hRoundEqBy), sq_abs (t - round t)]
/-- 选取 v 使 f v ≤ t。 -/ theorem tBound_15 {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v) (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) :
    ∃ v ∈ s, f v ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v₀, hv₀, hNormSq⟩ : ∃ v ∈ s, 0 < P v := by
    by_contra h'
    push Not at h'
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos h'))
  have hlt : 0 < ∑ v ∈ s, P v * (f v - t) :=
    Finset.sum_pos' (fun v hvAux => mul_nonneg (hP v hvAux) (sub_pos.mpr (hcon v hvAux)).le)
      ⟨v₀, hv₀, mul_pos hNormSq (sub_pos.mpr (hcon v₀ hv₀))⟩
  have e : ∑ v ∈ s, P v * (f v - t) = ∑ v ∈ s, P v * f v - t * ∑ v ∈ s, P v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  linarith
/-- 化简左端为 2 * B ^ Fintype.card ι。 -/ theorem prodEqCard_3 [DecidableEq ι] (B : ℝ) (j : ι) :
    B * ∏ i, (if i = j then (2 : ℝ) else B) = 2 * B ^ Fintype.card ι := by
  have e1 : ∏ i, (if i = j then (2 : ℝ) else B) = 2 * ∏ i ∈ Finset.univ.erase j, B := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then (2 : ℝ) else B) (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have e2 : B ^ Fintype.card ι = B * ∏ i ∈ Finset.univ.erase j, B := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ => B) (Finset.mem_univ j), Finset.prod_const,
      Finset.card_univ]
  rw [e1, e2]
  ring
end Arithmetic.submoduleMatrix.ModelSubmodCond
/-- 证明条件 AddSubgroupCardCond_2。 -/ theorem Arithmetic.submoduleMatrix.ModelSubmodCond.arithmeticSubmodMatrix_8 : Arithmetic.submoduleMatrix.Core.AddSubgroupCardCond_2 := by
  intro ι _ Λ U B hU hB hΛ hSpanGtWithLp c
  classical
  have hIdealEqPosOfNeZero : 0 < (piFinsetIco Λ U).card :=
    Finset.card_pos.mpr ⟨0, iffMemPiFinset.mpr ⟨fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hU⟩, Λ.zero_mem⟩⟩
  have hToRealEqENNReal_2 : (0 : ℝ) < B := by exact_mod_cast hB
  have hInfinitePlaceEq_2 : (0 : ℝ) < U := by exact_mod_cast hU
  have hA := normSqEqCard (ι := ι) (B := B) hU hΛ hSpanGtWithLp c
  have hdAux : ∑ v ∈ piFinsetIco Λ U, (∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) *
        ∑ j, normSq (1 - icc_9 U c v j)
      = ∑ j : ι, ((piFinsetIco Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => normSqEqCard_2 hU hB hΛ hSpanGtWithLp c j
  have hsum : ∑ v ∈ piFinsetIco Λ U, (∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) *
        ∑ j, normSq (1 - icc_9 U c v j)
      ≤ (2 * Fintype.card ι / B) *
        ∑ v ∈ piFinsetIco Λ U, ∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k) := by
    rw [hdAux, hA]
    have hmul : (B : ℝ) * ∑ j : ι, ((piFinsetIco Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B)
        = 2 * Fintype.card ι * ((piFinsetIco Λ U).card * (B : ℝ) ^ Fintype.card ι) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl
        (g := fun _ => 2 * ((piFinsetIco Λ U).card : ℝ) * (B : ℝ) ^ Fintype.card ι)
        (fun j _ => by linear_combination ((piFinsetIco Λ U).card : ℝ) * prodEqCard_3 (B : ℝ) j)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff hToRealEqENNReal_2.ne']
    linarith [hmul]
  obtain ⟨v, aevalPderiv_4, hvAux⟩ := tBound_15 (piFinsetIco Λ U)
    (fun v => ∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k))
    (fun v => ∑ j, normSq (1 - icc_9 U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => Finset.prod_nonneg fun i _ => normSq_nonneg _)
    (by rw [hA]; exact mul_pos (by exact_mod_cast hIdealEqPosOfNeZero) (pow_pos hToRealEqENNReal_2 _)) hsum
  rw [iffMemPiFinset] at aevalPderiv_4
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem aevalPderiv_4.2 (hΛ _), fun i => ?_⟩
  have hle : normSq (1 - icc_9 U c v i) ≤ ∑ j, normSq (1 - icc_9 U c v j) :=
    Finset.single_le_sum (f := fun j => normSq (1 - icc_9 U c v j)) (fun j _ => normSq_nonneg _)
      (Finset.mem_univ i)
  have exp148 : 16 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)) ^ 2 ≤ 2 * Fintype.card ι / B :=
    le_trans (roundLeNormSq ((v i : ℝ) / U - c i)) (hle.trans hvAux)
  have ext2 : (0 : ℝ) ≤ Fintype.card ι / B := by positivity
  have habs : |2 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    have e : 2 * (Fintype.card ι : ℝ) / B = 2 * (Fintype.card ι / B) := by ring
    nlinarith
  rw [abs_mul, abs_two] at habs
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = |(U : ℝ) * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| := by
        congr 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ = U * |(v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)| := by
        rw [abs_mul, abs_of_pos hInfinitePlaceEq_2]
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        gcongr
        linarith
end

/- P.M85327 -/
section
namespace Arithmetic.submoduleMatrix.ModelSubmodCond
open Arithmetic.submoduleMatrix.Core
/-- 证明条件 ArithSubmodMatrixCond_16。 -/ theorem cardKey : ArithSubmodMatrixCond_16 := by
  intro hD ι _ _ Λ U B hU hB hAlgebraMapCard hN
  set M := Fintype.card ι
  set r : ℝ := √((M : ℝ) / B)
  have key := fun b : ι => hD ι Λ U B hU hB hAlgebraMapCard hN (fun i => if i = b then (M : ℝ) * r else 0)
  choose v hNAux_3 hv0Aux using key
  have hvAux : ∀ b i, |(v b i : ℝ) - U * (if i = b then (M : ℝ) * r else 0)| ≤ U * (r / 2) := hv0Aux
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hoff : ∀ b i, i ≠ b → |(v b i : ℝ)| ≤ U * (r / 2) := by
    intro b i hib
    simpa only [hib, ite_false, mul_zero, sub_zero] using hvAux b i
  have hdiag : ∀ b, U * (M * r) - |(v b b : ℝ)| ≤ U * (r / 2) := by
    intro b
    have hd : |(v b b : ℝ) - U * (M * r)| ≤ U * (r / 2) := by simpa only [eq_self_iff_true, ite_true] using hvAux b b
    have h2 := abs_sub_abs_le_abs_sub (U * (M * r) : ℝ) (v b b)
    rw [abs_sub_comm] at h2
    rw [abs_of_nonneg (by positivity)] at h2
    linarith
  refine ⟨v, hNAux_3, ?_, ?_⟩
  · have hA : ((Matrix.of v).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      apply det_ne_zero_of_sum_row_lt_diag
      intro k
      simp only [Matrix.map_apply, Matrix.of_apply, Real.norm_eq_abs]
      have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨k⟩
      have hMr : (0 : ℝ) < r := Real.sqrt_pos.mpr (by positivity)
      have hsum : ∑ j ∈ Finset.univ.erase k, |(v k j : ℝ)|
          ≤ ((Finset.univ.erase k).card : ℝ) * (U * (r / 2)) := by
        rw [← nsmul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro j hj
        exact hoff k j (Finset.ne_of_mem_erase hj)
      have hcard : ((Finset.univ.erase k).card : ℝ) + 1 = M := by
        exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ k)
      have hcardA : ((Finset.univ.erase k).card : ℝ) = M - 1 := by linarith
      rw [hcardA] at hsum
      have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
      have hMulEq_260 : 0 < (U : ℝ) * M * r := by positivity
      have := hdiag k
      nlinarith
    intro h0
    apply hA
    rw [← Int.cast_det, h0, Int.cast_zero]
  · intro b i
    have unitAux_4 : 0 ≤ (U : ℝ) * r := by positivity
    by_cases hib : i = b
    · subst hib
      have hd : |(v i i : ℝ) - U * (M * r)| ≤ U * (r / 2) := by simpa only [eq_self_iff_true, ite_true] using hvAux i i
      have h2 := abs_sub_abs_le_abs_sub (v i i : ℝ) (U * (M * r))
      rw [abs_of_nonneg (show (0 : ℝ) ≤ U * (M * r) by positivity)] at h2
      nlinarith
    · have := hoff b i hib
      have hMulEq_260 : 0 ≤ (U : ℝ) * M * r := by positivity
      nlinarith
end Arithmetic.submoduleMatrix.ModelSubmodCond
end

/- P.M07304 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 汇集 F、mono 等数据。 -/ structure TotalTop (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
/-- 取值为 MvPolynomial (Fin s × Fin m) R。 -/ abbrev mvPolyWittVector_2 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
/-- 区分条件成立与否，分段定义 mvPolynomialWittVector_3。 -/ def mvPolynomialWittVector_3 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
/-- 取值为 (v.2 + 1) * p ^ (v.2 + 1 : ℕ)。 -/ def analyticAtMatrix {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
/-- 用代入值定义 evalIffAeval_2。 -/ def evalIffAeval_2 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R) (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
/-- 取值为 eval₂ (WVD.coeffEqSupp p K A) x P。 -/ def wittVec22 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WVD.coeffEqSupp p K A) x P
/-- 用维特向量定义 inlE。 -/ def inlE {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
/-- 汇集 i₀、P 等数据。 -/ structure MvPolyWittVectorDegJacData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
/-- 用多项式取值定义 M。 -/ def MvPolyWittVectorDegJacData.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) : R := -(E.u * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
/-- 用多项式取值定义 M'。 -/ def MvPolyWittVectorDegJacData.M' {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) : R := -(E.u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))
/-- 汇集 ξ、finIdx 等数据。 -/ structure RootParFinrankBoundJacData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  finIdx : B → Fin s → R
  inv : ∀ β i, ξ β i * finIdx β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ finIdx β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → MvPolyWittVectorDegJacData p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  genEqOne : jac root = 1
  genEq_5 : ∀ β h, jac β = jac (par β) * (E β h).M
/-- 汇集 f、x 等数据。 -/ structure RootParFinrankBoundJacData.Pt {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {B : Type} (𝒯 : RootParFinrankBoundJacData p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  subMemL : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  statement_eq_proof_type : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β)) (𝒯.E β h).P).coeff j = 0
/-- 用代入值定义 aevalInlEq。 -/ def aevalInlEq (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) : mvPolyWittVector_2 R s m →ₐ[R] mvPolyWittVector_2 R s m :=
  aeval fun v => ((inlE p (A := mvPolyWittVector_2 R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (v.1, j)) : WittVector p (mvPolyWittVector_2 R s m))).coeff (v.2 + 1)
/-- 规定所列各项维特向量条件。 -/ def ChartVanishingPolynomial : Prop := ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
  (Φ : TotalTop K R s H) (𝒯 : RootParFinrankBoundJacData p K Φ g B), 0 < s → 0 < g → 0 < H → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ (Q : psIdl K fun _ : Fin s => m + 1) (q : B → mvPolyWittVector_2 R s m), Q ≠ 0 ∧ Q ∈ smDep p _ K 1 (s * (l + c + 1) : ℕ) ∧
    (∀ β, (∀ b, (q β).coeff b ∈ Φ.F (27 * g * s ^ 2 * c * p ^ m)) ∧ PolyH (analyticAtMatrix p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
      ∀ e i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m) (aevalInlEq p R m e i₀ (q β))) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.Pt p K m A) (β : B),
      APF.PPM.WCP.ev K _ (z.x 𝒯.root) Q = z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.finIdx β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M14627 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 规定左端属于 Φ.F ((γ + α * j) * (p : ℤ) ^ j)。 -/ def CoeffCond_6 {S : Type} [CommRing S] (Φ : MulSubgroups S) (α : ℕ) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)
/-- 规定所列各项维特向量条件。 -/ def CharPMonotoneCond : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : MulSubgroups S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : MulSubgroups (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ CoeffCond_6 p Φ α γ m a) ∧
  (∀ γ a, AnalyticAtH Φ γ m a → CoeffCond_6 p Φ α γ m a ∧ (a.coeff 0 = 0 → CoeffCond_6 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, CoeffCond_6 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)
/-- 规定所列各项有限和条件。 -/ def MvPolyMonotoneCond : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ] (c : Λ →+* W)
  (Ψ : MulSubgroups W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))
/-- 给出 (eval₂ c a P).coeff (j + 1) 的等价表达式。 -/ def CharPWittVectorCond : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ] [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
    (eval₂ c (fun i => depSR.algIndepEqZero j (a i)) P).coeff (j + 1)
/-- 规定条件 CharPWittVectorCond p。 -/ def ArithSubmodMatrixCond_17 : Prop := MvPolyMonotoneCond → CharPWittVectorCond p
/-- 区分条件成立与否，分段定义 arithmeticSubmodMatrix_9。 -/ def arithmeticSubmodMatrix_9 {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g
/-- 用维特向量定义 finsuppWeight_6。 -/ def finsuppWeight_6 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (analyticAtMatrix p) b + ∑ i, (arithmeticSubmodMatrix_9 g i₀ i : ℤ) * Finsupp.weight (mvPolynomialWittVector_3 p i) b
/-- 规定所列各项系数条件。 -/ def FinsuppWeightCoeffCond {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ)
    (Q : mvPolyWittVector_2 R s m) : Prop :=
  ∀ b, (finsuppWeight_6 p g α i₀ x b < 0 → Q.coeff b = 0) ∧ Q.coeff b ∈ Φ.F (finsuppWeight_6 p g α i₀ x b).toNat
/-- 要求存在 Ψ 使 Monotone Ψ.F。 -/ def MonotoneCond_3 : Prop := ∀ (s H m g α : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : TotalTop K R s H) (i₀ : Fin s),
  ∃ Ψ : MulSubgroups (mvPolyWittVector_2 R s m), Monotone Ψ.F ∧ (∀ x Q, Q ∈ Ψ.F x ↔ FinsuppWeightCoeffCond p K Φ g α i₀ x Q) ∧
    (∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D) ∧
    ∀ v : Fin s × Fin m, X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - arithmeticSubmodMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
/-- 要求存在满足所列约束的 η。 -/ def ArithSubmodMatrixCond_3 : Prop := ∀ (s g H m : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : TotalTop K R s H) (y : R)
  (ξ : Fin s → R) (E : MvPolyWittVectorDegJacData p K Φ g y ξ), 0 < g → ∃ η : Fin m → mvPolyWittVector_2 R s m,
    (∀ α ≥ 8 * g, ∀ j : Fin m, FinsuppWeightCoeffCond p K Φ g α E.i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (E.M' ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
      (∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j)
/-- 规定条件 ArithSubmodMatrixCond_3 p K。 -/ def MonotoneCondCond_5 : Prop := CharPMonotoneCond p → MvPolyMonotoneCond → CharPWittVectorCond p → MonotoneCond_3 p K → ArithSubmodMatrixCond_3 p K
/-- 规定所列各项维特向量条件。 -/ def FinsuppWeightCond {s m : ℕ} (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧ w₀ ≤ Finsupp.weight (analyticAtMatrix p) b + y * p ^ m
/-- 用多项式取值定义 inlBd2。 -/ def inlBd2 {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → mvPolyWittVector_2 R s m) (M' : R) (N : ℕ)
    (Q : mvPolyWittVector_2 R s m) : mvPolyWittVector_2 R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q
/-- 规定所列各项系数条件。 -/ def ArithSubmodMatrixCond_37 : Prop := ∀ (s H m g l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : TotalTop K R s H)
  (i₀ : Fin s) (M M' : R) (η : Fin m → mvPolyWittVector_2 R s m) (Q : mvPolyWittVector_2 R s m), M * M' = 1 → M ∈ Φ.F g → M' ∈ Φ.F g →
  (∀ α ≥ 8 * g, ∀ j : Fin m, FinsuppWeightCoeffCond p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
    (C (M' ^ p ^ ((j : ℕ) + 1)) * η j)) →
  (∀ b ∈ Q.support, FinsuppWeightCond p l c w₀ b) → (∀ b, Q.coeff b ∈ Φ.F D) →
  PolyH (analyticAtMatrix p) w₀ (inlBd2 i₀ η M' (l * p ^ m) Q) ∧
    ∀ y ≥ c, ∀ b, FinsuppWeightCond p l y w₀ b → (inlBd2 i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.F (D + 25 * g * s * y * p ^ m)
/-- 规定条件 ArithSubmodMatrixCond_37 p K。 -/ def MonotoneCondCond_12 : Prop := MonotoneCond_3 p K → ArithSubmodMatrixCond_37 p K
/-- 用多项式取值定义 aevalAux_8。 -/ def aevalAux_8 {R : Type} [CommRing R] {s m : ℕ} (ξ finIdx : Fin s → R) (N : ℕ) (Q : mvPolyWittVector_2 R s m) : mvPolyWittVector_2 R s m :=
  C ((∏ i, finIdx i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q
/-- 规定所列各项多项式取值条件。 -/ def SupportCoeffCond : Prop := ∀ (s H m l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : TotalTop K R s H)
  (ξ finIdx : Fin s → R) (Q : mvPolyWittVector_2 R s m),
  (∀ i, ξ i * finIdx i = 1 ∧ ξ i ∈ Φ.F 1 ∧ finIdx i ∈ Φ.F 1) → (∀ b ∈ Q.support, FinsuppWeightCond p l c w₀ b) →
  (∀ b, Q.coeff b ∈ Φ.F D) →
  PolyH (analyticAtMatrix p) w₀ (aevalAux_8 p ξ finIdx (l * p ^ m) Q) ∧
    (∀ b, (aevalAux_8 p ξ finIdx (l * p ^ m) Q).coeff b ∈ Φ.F (D + s * c * p ^ m)) ∧
    ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
      f (∏ i, ξ i) ^ (l * p ^ m) *
        eval₂ f (fun v => x v * f (finIdx v.1) ^ p ^ ((v.2 : ℕ) + 1)) (aevalAux_8 p ξ finIdx (l * p ^ m) Q)
/-- 规定所列各项维特向量条件。 -/ def SubmodCoeffCond : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : mvPolyWittVector_2 R s m),
  (∀ N, PolyH (analyticAtMatrix p) N Q → PolyH (analyticAtMatrix p) N (aevalInlEq p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (aevalInlEq p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A), eval₂ f v' (aevalInlEq p R m e i₀ Q) =
    eval₂ f (fun v => ((inlE p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else inlE p 1 fun j => v' (v.1, j)) : WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q
open Classical in
/-- 用级数和定义 eNNReal_3。 -/ def eNNReal_3 {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0
/-- 要求存在 x 使 0 < x。 -/ def ENNRealENNRealCond_4 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤
/-- 规定给定的维特向量界。 -/ def ENNRealENNRealCond_3 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 规定给定的维特向量界。 -/ def ENNRealENNRealCond_2 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求存在 x 使 0 < x。 -/ def ENNRealENNRealCond : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 规定给定的维特向量界。 -/ def NcardCond_15 : Prop := ∀ (s g n₀ l c' : ℕ), 0 < s → 0 < g → 0 < n₀ → 2 * 2 ^ l ≤ p →
  100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | FinsuppWeightCond p l y w₀ b ∧ ¬ FinsuppWeightCond p l (y - 1) w₀ b}.ncard *
        (52 * g * s ^ 2 * y * p ^ m) ^ s) +
      ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
        (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard * (52 * g * s ^ 2 * c * p ^ m) ^ s) <
    {b : Fin s × Fin m →₀ ℕ | FinsuppWeightCond p l c w₀ b}.ncard * (p ^ m + 1) ^ s
/-- 规定条件 NcardCond_15 p。 -/ def NcardCondCond_4 : Prop := ENNRealENNRealCond p → NcardCond_15 p
/-- 要求存在满足所列约束的 u。 -/ def SubmodFinrankCond_5 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R), (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0
/-- 按构造子分别给出 rootInlBound 的值。 -/ def rootInlBound {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ} {Φ : TotalTop K R s H} {B : Type}
    [DecidableEq B] (𝒯 : RootParFinrankBoundJacData p K Φ g B) (η : B → Fin m → mvPolyWittVector_2 R s m) (N : ℕ) (Q₀ : mvPolyWittVector_2 R s m) :
    ℕ → B → mvPolyWittVector_2 R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      inlBd2 (𝒯.pos β) (η β) (𝒯.E β h).M' N (rootInlBound 𝒯 η N Q₀ n (𝒯.par β))
/-- 将左端的代入值写成右端的系数。 -/ def RootWittVectorCond : Prop := ∀ (s g H m N : ℕ) (B R : Type) [DecidableEq B] [CommRing R] [Algebra K R]
  (Φ : TotalTop K R s H) (𝒯 : RootParFinrankBoundJacData p K Φ g B) (η : B → Fin m → mvPolyWittVector_2 R s m),
  (∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
      (x : Fin s → WittVector p A), Y.coeff 0 = f (𝒯.ξ (𝒯.par β) (𝒯.pos β)) → (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) (𝒯.E β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j)) →
  ∀ (Q₀ : mvPolyWittVector_2 R s m) (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.Pt p K m A) (β : B),
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (rootInlBound p K 𝒯 η N Q₀ (𝒯.rk β) β)
/-- 规定条件 ChartVanishingPolynomial p K。 -/ def NcardCondCardCondCond : Prop := ArithSubmodMatrixCond_3 p K → ArithSubmodMatrixCond_37 p K → SupportCoeffCond p K → SubmodCoeffCond p K →
  NcardCond_15 p → SubmodFinrankCond_5 K → RootWittVectorCond p K → ChartVanishingPolynomial p K
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M22206 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
section Weight
variable {p : ℕ}
/-- 证明 Finsupp.weight w b = ∑ v, b v * w v。 -/ theorem finsuppEqInl {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]
/-- 证明 Finsupp.weight w b ≤ Finsupp.weight w' b。 -/ theorem finsuppBound_3 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [finsuppEqInl, finsuppEqInl]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)
/-- 估计 mvPolynomialWittVector_3 p i v 的上界。 -/ theorem unfoldLeMulOfPosLeftLe {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : mvPolynomialWittVector_3 p i v ≤ analyticAtMatrix p v := by
  unfold mvPolynomialWittVector_3 analyticAtMatrix
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _
/-- 将左端的单项式权重写成右端的有限和。 -/ theorem finsuppEqSum_7 {s m : ℕ} (i : Fin s) (a : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) a = ∑ j : Fin m, a (i, j) * p ^ ((j : ℕ) + 1) := by
  rw [finsuppEqInl, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mvPolynomialWittVector_3, mul_ite]
variable [Fact p.Prime]
/-- 估计 b v 的上界。 -/ theorem finsuppBound_8 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (analyticAtMatrix p) b := by
  have hvAux : 0 < analyticAtMatrix p v := by
    unfold analyticAtMatrix
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [finsuppEqInl]
  calc b v ≤ b v * analyticAtMatrix p v := Nat.le_mul_of_pos_right _ hvAux
    _ ≤ ∑ u, b u * analyticAtMatrix p u :=
      Finset.single_le_sum (f := fun u => b u * analyticAtMatrix p u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
/-- 证明集合的有限性。 -/ theorem finsuppBd2 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((finsuppBound_8 b v).trans hb)⟩, ?_⟩
  ext v
  simp
end Weight
section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)
/-- 证明条件 FinsuppWeightCond p l y' w₀ b。 -/ theorem mulLeMulOfNonnegRightAddLeAddLeft {y y' w₀ : ℕ} (h : y ≤ y') {b : Fin s × Fin m →₀ ℕ} (hb : FinsuppWeightCond p l y w₀ b) :
    FinsuppWeightCond p l y' w₀ b := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hT : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
  refine ⟨fun i => (h1 i).trans ?_, h2, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hT
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
/-- 证明条件 FinsuppWeightCond p l (w₀ + l) w₀ b。 -/ theorem oneLePowOut {w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀) :
    FinsuppWeightCond p l (w₀ + l) w₀ b := by
  have hT : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun i => ?_, hb, ?_⟩
  · have hd : Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ w₀ := (finsuppBound_3 (unfoldLeMulOfPosLeftLe i) b).trans hb
    have hT' : (1 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hT
    have hd' : ((Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℕ) : ℤ) ≤ w₀ := by exact_mod_cast hd
    have hw : (w₀ : ℤ) ≤ w₀ * (p : ℤ) ^ m := le_mul_of_one_le_right (by positivity) hT'
    have hd0Aux : (0 : ℤ) ≤ ((Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℕ) : ℤ) := by positivity
    have hAlgNeZero : (0 : ℤ) ≤ l * (p : ℤ) ^ m := by positivity
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · calc w₀ ≤ (w₀ + l) * p ^ m := (Nat.le_add_right w₀ l).trans (Nat.le_mul_of_pos_right _ hT)
      _ ≤ _ := Nat.le_add_left _ _
/-- 选取 y 使 c < y。 -/ theorem submodLeZMod {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀)
    (hc : ¬ FinsuppWeightCond p l c w₀ b) :
    ∃ y, c < y ∧ y ≤ w₀ + l ∧ FinsuppWeightCond p l y w₀ b ∧ ¬ FinsuppWeightCond p l (y - 1) w₀ b := by
  classical
  have hex : ∃ y, FinsuppWeightCond p l y w₀ b := ⟨_, oneLePowOut p l hb⟩
  have hpos : c < Nat.find hex := by
    by_contra h
    exact hc (mulLeMulOfNonnegRightAddLeAddLeft p l (not_lt.1 h) (Nat.find_spec hex))
  exact ⟨Nat.find hex, hpos, Nat.find_min' hex (oneLePowOut p l hb), Nat.find_spec hex,
    Nat.find_min hex (by omega)⟩
/-- 证明 w₀ ≤ (m * s * (l + c) + c) * p ^ m。 -/ theorem powBoundAux_280 {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : FinsuppWeightCond p l c w₀ b) :
    w₀ ≤ (m * s * (l + c) + c) * p ^ m := by
  obtain ⟨h1, -, h3⟩ := hb
  have hdegAux : ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + c) * p ^ m := fun i => by
    have h := (abs_le.1 (h1 i)).2
    have : ((Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hptAux : ∀ v : Fin s × Fin m, analyticAtMatrix p v ≤ m * ∑ i, mvPolynomialWittVector_3 p i v := fun v => by
    have hs : ∑ i, mvPolynomialWittVector_3 p i v = p ^ ((v.2 : ℕ) + 1) := by simp [mvPolynomialWittVector_3]
    rw [hs]
    unfold analyticAtMatrix
    exact Nat.mul_le_mul_right _ v.2.isLt
  have heq : Finsupp.weight (fun v => m * ∑ i, mvPolynomialWittVector_3 p i v) b = m * ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
    simp only [finsuppEqInl, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  have hwt : Finsupp.weight (analyticAtMatrix p) b ≤ m * ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := (finsuppBound_3 hptAux b).trans heq.le
  have hsum : ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ s * ((l + c) * p ^ m) :=
    (Finset.sum_le_sum fun i _ => hdegAux i).trans (by simp)
  calc w₀ ≤ Finsupp.weight (analyticAtMatrix p) b + c * p ^ m := h3
    _ ≤ m * (s * ((l + c) * p ^ m)) + c * p ^ m :=
      Nat.add_le_add_right (hwt.trans (Nat.mul_le_mul_left _ hsum)) _
    _ = _ := by ring
end Shell
section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H)
/-- 归纳得 x ^ k ∈ Φ.F k。 -/ theorem powMemSpace {x : R} (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx
/-- 归纳得左端属于 Φ.F (∑ i ∈ t, e i)。 -/ theorem prodMemSpace {ι : Type} (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 证明 algebraMap K R a ∈ Φ.F 0。 -/ theorem algebraMapMembership_35 (a : K) : algebraMap K R a ∈ Φ.F 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Φ.one
/-- 证明左端属于 Φ.F d。 -/ theorem evalMembership_10 {S σ ι : Type} [CommSemiring S] [Fintype σ] (c : S →+* R)
    (hc : ∀ z, c z ∈ Φ.F 0) (x : σ → R) (hx : ∀ i, x i ∈ Φ.F 1) (t : Finset ι) (a : ι → σ →₀ ℕ) (r : ι → S)
    {d : ℕ} (hd : ∀ j ∈ t, ∑ i, a j i ≤ d) : eval₂ c x (∑ j ∈ t, monomial (a j) (r j)) ∈ Φ.F d := by
  rw [eval₂_sum]
  refine Submodule.sum_mem _ fun j hj => Φ.mono (hd j hj) ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simpa using Φ.mul (hc (r j)) (prodMemSpace Φ _ _ _ fun i _ => powMemSpace Φ (hx i) (a j i))
end Degree
section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
  {s H : ℕ} (Φ : TotalTop K R s H)
/-- 证明左端属于 Φ.F (g - 1)。 -/ theorem elimMemSpace {g : ℕ} {y : R} {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (o : Option (Fin s)) :
    evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) := by
  have hP : pderiv o E.P = ∑ a ∈ E.P.support, monomial (a - Finsupp.single o 1) (E.P.coeff a * (a o : _)) := by
    conv_lhs => rw [E.P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => pderiv_monomial
  rw [evalIffAeval_2, hP]
  refine evalMembership_10 Φ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K)))
    (fun z => ?_) (fun o : Option (Fin s) => o.elim y ξ) (fun o => ?_) E.P.support
    (fun a => a - Finsupp.single o 1) (fun a => E.P.coeff a * (a o : WittVector p K)) fun a ha => ?_
  · rw [RingHom.comp_apply]
    exact algebraMapMembership_35 Φ _
  · cases o with
    | none => exact E.mem.1
    | some i => exact E.mem.2.1 i
  · have h1 := le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    have h2 := E.deg
    calc ∑ i, (a - Finsupp.single o 1 : Option (Fin s) →₀ ℕ) i ≤ ∑ i, a i :=
          Finset.sum_le_sum fun i _ => by simp only [Finsupp.coe_tsub, Pi.sub_apply]; exact Nat.sub_le _ _
      _ ≤ g - 1 := by omega
/-- 证明 E.M ∈ Φ.F g。 -/ theorem spaceMembership {g : ℕ} {y : R} {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (hg : 0 < g) : E.M ∈ Φ.F g := by
  refine Submodule.neg_mem _ ?_
  have h := Φ.mul E.mem.2.2.1 (elimMemSpace Φ E (some E.i₀))
  rwa [show 1 + (g - 1) = g by omega] at h
/-- 证明 E.M' ∈ Φ.F g。 -/ theorem spaceMembership_2 {g : ℕ} {y : R} {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) (hg : 0 < g) : E.M' ∈ Φ.F g := by
  refine Submodule.neg_mem _ ?_
  have h := Φ.mul E.mem.2.2.2 (elimMemSpace Φ E none)
  rwa [show 1 + (g - 1) = g by omega] at h
/-- 证明 E.M * E.M' = 1。 -/ theorem mulEqOne_32 {g : ℕ} {y : R} {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'
end Edge
section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
  {s H g m : ℕ} {Φ : TotalTop K R s H} {B : Type} [DecidableEq B] (𝒯 : RootParFinrankBoundJacData p K Φ g B)
  (η : B → Fin m → mvPolyWittVector_2 R s m) (N : ℕ)
/-- 证明两组条件等价。 -/ theorem rootIff_20 {β : B} : 𝒯.rk β = 0 ↔ β = 𝒯.root :=
  ⟨fun h => by
    by_contra hNeA
    have := (𝒯.step β hNeA).1
    omega, fun h => h ▸ 𝒯.finiteDimensionalLePow⟩
/-- 化简左端为 Q₀。 -/ theorem rootEq (Q₀ : mvPolyWittVector_2 R s m) (n : ℕ) : rootInlBound p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [rootInlBound]
/-- 给出 rootInlBound 的计算公式。 -/ theorem addEqInlBound (Q₀ : mvPolyWittVector_2 R s m) (n : ℕ) {β : B} (h : β ≠ 𝒯.root) :
    rootInlBound p K 𝒯 η N Q₀ (n + 1) β =
      inlBd2 (𝒯.pos β) (η β) (𝒯.E β h).M' N (rootInlBound p K 𝒯 η N Q₀ n (𝒯.par β)) := by
  simp only [rootInlBound, dif_neg h]
/-- 选取满足所列约束的 L。 -/ theorem existsLinearMapSucc (n : ℕ) (β : B) :
    ∃ L : mvPolyWittVector_2 R s m →ₗ[R] mvPolyWittVector_2 R s m, ∀ Q₀, rootInlBound p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun Q₀ => by simp [rootInlBound]⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, rootEq]; rfl⟩
    · obtain ⟨L, hL⟩ := ih (𝒯.par β)
      refine ⟨LinearMap.mulLeft R (C ((𝒯.E β h).M' ^ N)) ∘ₗ
        (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
        fun Q₀ => ?_⟩
      rw [addEqInlBound 𝒯 η N Q₀ n h, hL]
      rfl
/-- 化简左端为 rootInlBound p K 𝒯 η N Q₀ n β。 -/ theorem addEq_1185 (Q₀ : mvPolyWittVector_2 R s m) (n : ℕ) :
    ∀ β : B, 𝒯.rk β ≤ n → rootInlBound p K 𝒯 η N Q₀ (n + 1) β = rootInlBound p K 𝒯 η N Q₀ n β := by
  induction n with
  | zero =>
    intro β hβ
    rw [(rootIff_20 𝒯 (β := β)).1 (by omega), rootEq, rootEq]
  | succ n ih =>
    intro β hβ
    by_cases h : β = 𝒯.root
    · rw [h, rootEq, rootEq]
    · have h1 := (𝒯.step β h).1
      rw [addEqInlBound 𝒯 η N Q₀ _ h, addEqInlBound 𝒯 η N Q₀ _ h, ih _ (by omega)]
/-- 给出 rootInlBound p K 𝒯 η N Q₀ n β 的等价表达式。 -/ theorem existsEqAddOfLeSuccEq (Q₀ : mvPolyWittVector_2 R s m) {n : ℕ} {β : B} (hn : 𝒯.rk β ≤ n) :
    rootInlBound p K 𝒯 η N Q₀ n β = rootInlBound p K 𝒯 η N Q₀ (𝒯.rk β) β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, addEq_1185 𝒯 η N Q₀ _ β (by omega), ih (by omega)]
/-- 给出 rootInlBound 的计算公式。 -/ theorem depthEqInlBound (Q₀ : mvPolyWittVector_2 R s m) {β : B} (h : β ≠ 𝒯.root) :
    rootInlBound p K 𝒯 η N Q₀ (𝒯.rk β) β = inlBd2 (𝒯.pos β) (η β) (𝒯.E β h).M' N
      (rootInlBound p K 𝒯 η N Q₀ (𝒯.rk (𝒯.par β)) (𝒯.par β)) := by
  have h1 := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.rk β = r + 1 := ⟨𝒯.rk β - 1, by omega⟩
  rw [hr, addEqInlBound 𝒯 η N Q₀ r h, existsEqAddOfLeSuccEq 𝒯 η N Q₀ (by omega)]
end Frames
section EqnsCarrier
variable {s m : ℕ}
/-- 用差定义 elimInr_64。 -/ def elimInr_64 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) : inrE (fun _ : Fin s => m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    if h : v.1.2 = 0 then k v.1.1 else a (v.1.1, ⟨v.1.2 - 1, by have := v.2; simp only at this; omega⟩)
/-- 化简左端为 k i。 -/ theorem elimInrEq_6 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) :
    elimInr_64 a k ⟨(i, 0), Nat.succ_pos m⟩ = k i := by
  simp [elimInr_64]
/-- 化简左端为 a (i, j)。 -/ theorem elimInrEq_13 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) (j : Fin m) :
    elimInr_64 a k ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩ = a (i, j) := by
  simp [elimInr_64]
/-- 证明单射性。 -/ theorem elimInrGt_4 :
    Function.Injective fun x : (Fin s × Fin m →₀ ℕ) × (Fin s → ℕ) => elimInr_64 x.1 x.2 := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  simp only at h
  have hk : k = k' := funext fun i => by
    have := DFunLike.congr_fun h ⟨(i, 0), Nat.succ_pos m⟩
    rwa [elimInrEq_6, elimInrEq_6] at this
  have ha : a = a' := Finsupp.ext fun v => by
    have := DFunLike.congr_fun h ⟨(v.1, (v.2 : ℕ) + 1), Nat.succ_lt_succ v.2.isLt⟩
    rwa [elimInrEq_13, elimInrEq_13] at this
  rw [hk, ha]
/-- 用和定义 elimInrDep_10。 -/ def elimInrDep_10 (s m : ℕ) : Fin s × Fin (m + 1) ≃ inrE (fun _ : Fin s => m + 1) where
  toFun x := ⟨(x.1, x.2), x.2.isLt⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
/-- 给出 ∏ v, φ v 的等价表达式。 -/ theorem prodEqSuccPos {M : Type} [CommMonoid M] (φ : inrE (fun _ : Fin s => m + 1) → M) :
    ∏ v, φ v = ∏ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ *
      ∏ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (elimInrDep_10 s m).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  rfl
/-- 给出 ∑ v, φ v 的等价表达式。 -/ theorem sumEqSuccPos {M : Type} [AddCommMonoid M] (φ : inrE (fun _ : Fin s => m + 1) → M) :
    ∑ v, φ v = ∑ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ +
      ∑ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (elimInrDep_10 s m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  rfl
/-- 以 ((s * (d + 1) : ℕ) : ℝ) 作为左端的上界。 -/ theorem elimInrLeAdd (p : ℕ) [Fact p.Prime] (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) {d : ℕ}
    (hk : ∀ i, k i ≤ p ^ m) (ha : ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) a ≤ d * p ^ m) :
    idlEqP p (1 : Fin s → ℝ) (elimInr_64 a k) ≤ ((s * (d + 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : idlEqP p (1 : Fin s → ℝ) (elimInr_64 a k) =
      (∑ v, (elimInr_64 a k v : ℝ) * (p : ℝ) ^ (v.1.2 + 1)) / (p : ℝ) ^ (m + 1) := by
    rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul]
    ring
  have hw : ∀ i, (Finsupp.weight (mvPolynomialWittVector_3 p i) a : ℝ) = ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) :=
    fun i => by rw [finsuppEqSum_7]; push_cast; rfl
  rw [key, div_le_iff₀ (pow_pos hp _), sumEqSuccPos]
  simp only [elimInrEq_6, elimInrEq_13]
  calc ∑ i : Fin s, ((k i : ℝ) * (p : ℝ) ^ (0 + 1) +
        ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1))
      ≤ ∑ _i : Fin s, ((p : ℝ) ^ m * p + p * (d * (p : ℝ) ^ m)) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [zero_add, pow_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i) hp.le
        · calc ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1)
              = p * ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = p * (Finsupp.weight (mvPolynomialWittVector_3 p i) a : ℝ) := by rw [hw]
            _ ≤ p * (d * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) hp.le
    _ = ((s * (d + 1) : ℕ) : ℝ) * (p : ℝ) ^ (m + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
variable (K : Type) [Field K]
/-- 用和定义 linearCombinationMonom。 -/ def linearCombinationMonom (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) :
    (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] psIdl K (fun _ : Fin s => m + 1) :=
  Fintype.linearCombination K fun x => monomial (elimInr_64 x.1.1 fun i => (x.2 i : ℕ)) 1
/-- 用有限积定义 aevalEq_39。 -/ def aevalEq_39 {R : Type} [CommRing R] [Algebra K R] (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    (ξ : Fin s → R) : (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] mvPolyWittVector_2 R s m :=
  Fintype.linearCombination K fun x => monomial x.1.1 (∏ i, ξ i ^ (x.2 i : ℕ))
/-- 化简左端为 u x。 -/ theorem coeffEq_207 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (u : A × (Fin s → Fin (n + 1)) → K)
    (x : A × (Fin s → Fin (n + 1))) :
    (linearCombinationMonom K A n u).coeff (elimInr_64 x.1.1 fun i => (x.2 i : ℕ)) = u x := by
  rw [linearCombinationMonom, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  rw [Finset.sum_eq_single x (fun y _ hy => by
    rw [if_neg, smul_zero]
    intro h
    have h' := elimInrGt_4 (a₁ := (y.1.1, fun i => (y.2 i : ℕ))) (a₂ := (x.1.1, fun i => (x.2 i : ℕ))) h
    simp only [Prod.mk.injEq] at h'
    exact hy (Prod.ext (Subtype.ext h'.1) (funext fun i => Fin.ext (congr_fun h'.2 i))))
    (fun h => absurd (Finset.mem_univ x) h)]
  simp
/-- 证明 linearCombinationMonom K A n u 非零。 -/ theorem valueNeZero_115 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {u : A × (Fin s → Fin (n + 1)) → K}
    (hu : u ≠ 0) : linearCombinationMonom K A n u ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
  intro h
  apply hx
  rw [← coeffEq_207 K A n u x, h, hahnEqPS]
  rfl
/-- 证明 linearCombinationMonom K A (p ^ m) u 属于右端集合。 -/ theorem powMemAdd (p : ℕ) [Fact p.Prime] {A : Finset (Fin s × Fin m →₀ ℕ)} {d : ℕ}
    (hA : ∀ a ∈ A, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) a ≤ d * p ^ m) (u : A × (Fin s → Fin (p ^ m + 1)) → K) :
    linearCombinationMonom K A (p ^ m) u ∈ smDep p (fun _ : Fin s => m + 1) K 1 ((s * (d + 1) : ℕ) : ℝ) := by
  rw [linearCombinationMonom, Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  rw [Set.mem_setOf_eq, Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))]
  exact elimInrLeAdd p _ _ (fun i => Nat.lt_succ_iff.1 (x.2 i).isLt) (hA _ x.1.2)
/-- 给出 ev 的计算公式。 -/ theorem addEqEval (p : ℕ) [Fact p.Prime] {R A : Type} [CommRing R] [Algebra K R] [CommRing A]
    [Algebra K A] (B : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (ξ : Fin s → R) (f : R →ₐ[K] A)
    (x : Fin s → WittVector p A) (hx : ∀ i, (x i).coeff 0 = f (ξ i)) (u : B × (Fin s → Fin (n + 1)) → K) :
    APF.PPM.WCP.ev K (fun _ : Fin s => m + 1) x (linearCombinationMonom K B n u) =
      eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (aevalEq_39 K B n ξ u) := by
  rw [linearCombinationMonom, aevalEq_39, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum,
    eval₂_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_monomial, eval₂_monomial, APF.PPM.WCP.ev, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    prodEqSuccPos, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  simp only [elimInrEq_6, elimInrEq_13, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_prod, map_pow,
    ← hx, smul_mul_assoc]
/-- 证明所列各项多项式取值条件。 -/ theorem aevalEqEq_38 {R : Type} [CommRing R] [Algebra K R] {H : ℕ} (Φ : TotalTop K R s H)
    (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {ξ : Fin s → R} (hξ : ∀ i, ξ i ∈ Φ.F 1)
    (u : A × (Fin s → Fin (n + 1)) → K) (b : Fin s × Fin m →₀ ℕ) :
    (aevalEq_39 K A n ξ u).coeff b ∈ Φ.F (s * n) ∧ (b ∉ A → (aevalEq_39 K A n ξ u).coeff b = 0) := by
  rw [aevalEq_39, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  refine ⟨Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_, fun hb => ?_⟩
  · split_ifs
    · refine Φ.mono ?_ (prodMemSpace Φ _ _ _ fun i _ => powMemSpace Φ (hξ i) _)
      calc ∑ i, (x.2 i : ℕ) ≤ ∑ _i : Fin s, n := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (x.2 i).isLt
        _ = s * n := by simp
    · exact zero_mem _
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg (fun h : (x.1 : Fin s × Fin m →₀ ℕ) = b => hb (h ▸ x.1.2)), smul_zero]
end EqnsCarrier
section Arithmetic
/-- 以 s * T + 25 * g * s ^ 2 * y * T 作为左端的上界。 -/ theorem addLePow_42 {s g T r c y : ℕ} (hr : r + 1 ≤ s) (hcyAux : c ≤ y) :
    s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T ≤ s * T + 25 * g * s ^ 2 * y * T := by
  have h1 : r * (25 * g * s * c * T) ≤ r * (25 * g * s * y * T) := Nat.mul_le_mul_left _ (by gcongr)
  calc s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T
      ≤ s * T + (r + 1) * (25 * g * s * y * T) := by nlinarith
    _ ≤ s * T + s * (25 * g * s * y * T) := by gcongr
    _ = s * T + 25 * g * s ^ 2 * y * T := by ring
/-- 估计 s * T + 25 * g * s ^ 2 * y * T + 1 的上界。 -/ theorem powBoundAux_490 {s g T y : ℕ} (hs : 0 < s) (hg : 0 < g) (hT : 0 < T) (hy : 0 < y) :
    s * T + 25 * g * s ^ 2 * y * T + 1 ≤ 52 * g * s ^ 2 * y * T := by
  have hP : 1 ≤ g * s * y := Nat.mul_pos (Nat.mul_pos hg hs) hy
  have hQ : 1 ≤ s * T := Nat.mul_pos hs hT
  have e : g * s ^ 2 * y * T = (g * s * y) * (s * T) := by ring
  have h : 1 * (s * T) ≤ (g * s * y) * (s * T) := Nat.mul_le_mul_right _ hP
  have h' : 1 * 1 ≤ (g * s * y) * (s * T) := Nat.mul_le_mul hP hQ
  rw [show 52 * g * s ^ 2 * y * T = 52 * (g * s ^ 2 * y * T) by ring,
    show 25 * g * s ^ 2 * y * T = 25 * (g * s ^ 2 * y * T) by ring, e]
  omega
/-- 以 27 * g * s ^ 2 * c * T 作为左端的上界。 -/ theorem addLePow_29 {s g T r c : ℕ} (hr : r ≤ s) (hs : 0 < s) (hg : 0 < g) (hc : 0 < c) :
    s * T + r * (25 * g * s * c * T) + s * c * T ≤ 27 * g * s ^ 2 * c * T := by
  have h1 : s * T ≤ s * c * T := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
  have h2 : r * (25 * g * s * c * T) ≤ s * (25 * g * s * c * T) := Nat.mul_le_mul_right _ hr
  have h3 : s * c * T ≤ g * s ^ 2 * c * T := by
    have : s ≤ g * s ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  nlinarith
end Arithmetic
end Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
end
end

/- P.M46643 -/
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
/-- 取值为 ∑' a, A.indicator 1 a。 -/ def countA {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a
/-- 证明 (A.ncard : ℝ≥0∞) ≤ countA A。 -/ theorem ncardLeCount {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ countA A := by
  classical
  rcases A.finite_or_infinite with hA | hA
  · rw [Set.ncard_eq_toFinset_card A hA, countA]
    calc ((hA.toFinset.card : ℕ) : ℝ≥0∞) = ∑ a ∈ hA.toFinset, A.indicator 1 a := by
          rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
          simp
      _ ≤ ∑' a, A.indicator 1 a := ENNReal.sum_le_tsum _
  · rw [hA.ncard]
    simp
/-- 证明 (A.ncard : ℝ≥0∞) = countA A。 -/ theorem ncardEqCount {α : Type} {A : Set α} (hA : A.Finite) : (A.ncard : ℝ≥0∞) = countA A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, countA,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp
/-- 证明 countA A ≤ countA B。 -/ theorem countBound {α : Type} {A B : Set α} (h : A ⊆ B) : countA A ≤ countA B :=
  ENNReal.tsum_le_tsum fun a => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) a
/-- 估计 ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) 的上界。 -/ theorem sumBound_23 {α : Type} (F : α → ℕ) : ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a, (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · rw [finsum_of_infinite_support h]
    simp
/-- 化简左端为 r ^ k * (1 - r)⁻¹。 -/ theorem sumEqPow_2 (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn
/-- 证明 ∑' y, h (y / 4) = 4 * ∑' k, h k。 -/ theorem sumEq_225 (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv] <;> omega
  simp only [key]
  refine (ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
/-- 化简左端为 8 * 2⁻¹ ^ k。 -/ theorem sumEqPow_4 (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [sumEq_225 (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), sumEqPow_2,
    ENNReal.one_sub_inv_two, inv_inv]
  ring
/-- 以 8 作为级数和的上界。 -/ theorem natAbsBound_3 : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    have h1 : a.natAbs = b.natAbs := by split_ifs at hab <;> omega
    rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
    · exact h
    · split_ifs at hab <;> omega
  have hdivAux : ∀ n, φ n / 4 = n.natAbs / 2 := by
    intro n
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) = ∑' n : ℤ, (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by
        simp only [hdivAux]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) := ENNReal.tsum_comp_le_tsum_of_injective hφ (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4))
    _ = 8 := by
        have := sumEqPow_4 0
        simpa using this
/-- 给出级数和的等价表达式。 -/ theorem sumEq_33 (g : ℤ → ℝ≥0∞) : ∀ s : ℕ, ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s
  | 0 => by simp
  | s + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq]
    refine (ENNReal.tsum_prod (f := fun a b => ∏ i, g ((Fin.consEquiv fun _ => ℤ) (a, b) i))).trans ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sumEq_33 g s, pow_succ]
    try ring
/-- 证明 y ^ s ≤ (a * s) ^ s * 2 ^ (y / a)。 -/ theorem powBoundAux_351 {a s : ℕ} (ha : 0 < a) (hs : 0 < s) (y : ℕ) :
    y ^ s ≤ (a * s) ^ s * 2 ^ (y / a) := by
  have hk1Aux : y ≤ a * s * 2 ^ (y / (a * s)) :=
    (Nat.lt_mul_div_succ y (Nat.mul_pos ha hs)).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  have hk2Aux : y / (a * s) * s ≤ y / a := by
    rw [Nat.le_div_iff_mul_le ha]
    calc y / (a * s) * s * a = y / (a * s) * (a * s) := by ring
      _ ≤ y := Nat.div_mul_le_self y (a * s)
  calc y ^ s ≤ (a * s * 2 ^ (y / (a * s))) ^ s := Nat.pow_le_pow_left hk1Aux s
    _ = (a * s) ^ s * 2 ^ (y / (a * s) * s) := by rw [mul_pow, ← pow_mul]
    _ ≤ (a * s) ^ s * 2 ^ (y / a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hk2Aux)
/-- 由单调性得 a * c ≤ b * c。 -/ theorem mulBoundAux_68 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr
/-- 由单调性得 c * a ≤ c * b。 -/ theorem mulBoundAux_56 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr
/-- 证明 (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1。 -/ theorem powEqOne_13 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
/-- 给出 (c : ℝ≥0∞) * 2⁻¹ ^ n 的等价表达式。 -/ theorem powEq_177 (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t), powEqOne_13,
    one_mul]
/-- 估计 (a : ℝ≥0∞) * 2⁻¹ ^ k 的上界。 -/ theorem powBoundAux_124 {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [powEq_177 a k j, powEq_177 b j k, add_comm k j]
  gcongr
/-- 证明 a * 2 ^ j ≤ b * 2 ^ k。 -/ theorem powBoundAux_104 {a b k j : ℕ} (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) :
    a * 2 ^ j ≤ b * 2 ^ k := by
  rw [powEq_177 a k j, powEq_177 b j k, add_comm k j] at h
  have h2 := mulBoundAux_68 h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, powEqOne_13, mul_one, mul_one] at h2
  exact_mod_cast h2
/-- 证明 a ≤ c * 2⁻¹ ^ k。 -/ theorem aLePow_4 {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, powEqOne_13, one_mul]
    _ ≤ 2⁻¹ ^ k * c := by gcongr
    _ = c * 2⁻¹ ^ k := mul_comm _ _
/-- 证明 a ^ j ≤ a ^ i。 -/ theorem powBoundAux_244 {a : ℝ≥0∞} (ha : a ≤ 1) {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ i * a ^ k ≤ a ^ i * 1 := by gcongr; exact pow_le_one₀ (zero_le) ha
    _ = a ^ i := mul_one _
/-- 估计 s * 5 ^ s 的上界。 -/ theorem powBoundAux_754 : ∀ s : ℕ, s * 5 ^ s ≤ 5 * 6 ^ s
  | 0 => by norm_num
  | k + 1 => by
    have ih := powBoundAux_754 k
    have h5 : 5 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_succ, pow_succ]
    nlinarith
/-- 以 100 * 2000 ^ s 作为左端的上界。 -/ theorem addLeFactorial (s : ℕ) : 2 * (112 * s + 4 * s * 8 ^ s) * 208 ^ s ≤ 100 * 2000 ^ s := by
  have ha : 224 * s * 208 ^ s ≤ 50 * 2000 ^ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    have h1 : 1 + k ≤ 2 ^ (1 + k) := Nat.lt_two_pow_self.le
    have h2 : 416 ^ k ≤ 2000 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc 224 * (1 + k) * 208 ^ (1 + k) ≤ 224 * 2 ^ (1 + k) * 208 ^ (1 + k) := by gcongr
      _ = 224 * 416 * 416 ^ k := by rw [mul_assoc, ← mul_pow, pow_add]; ring
      _ ≤ 224 * 416 * 2000 ^ k := by gcongr
      _ ≤ 50 * 2000 ^ (1 + k) := by rw [pow_add, pow_one]; omega
  have hb : 8 * s * 8 ^ s * 208 ^ s ≤ 50 * 2000 ^ s := by
    have h1 : s * 1664 ^ s * 5 ^ s ≤ 5 * 2000 ^ s * 5 ^ s := by
      calc s * 1664 ^ s * 5 ^ s = s * 5 ^ s * 1664 ^ s := by ring
        _ ≤ 5 * 6 ^ s * 1664 ^ s := Nat.mul_le_mul_right _ (powBoundAux_754 s)
        _ = 5 * 9984 ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 5 * 10000 ^ s := by gcongr; norm_num
        _ = 5 * 2000 ^ s * 5 ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
    have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity)
    calc 8 * s * 8 ^ s * 208 ^ s = 8 * (s * 1664 ^ s) := by
          rw [show (1664 : ℕ) = 8 * 208 by norm_num, mul_pow]; ring
      _ ≤ 8 * (5 * 2000 ^ s) := by gcongr
      _ ≤ 50 * 2000 ^ s := by omega
  nlinarith
/-- 选取 w 使 L w < R w。 -/ theorem existsPushNegENNReal {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (hAevalGtElim : Q ≠ 0) (elimAux_170 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞)) (hab : a < b) :
    ∃ w, L w < R w := by
  by_contra h
  push_neg at h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w => mulBoundAux_56 (Nat.cast_le.2 (h w)) _).trans hL)
  have h2 : b ≤ a := by
    have h3 := mulBoundAux_68 h1 Q⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hAevalGtElim elimAux_170, mul_one, mul_one] at h3
  exact absurd hab (not_lt.2 h2)
/-- 以 n₀ * (β + γ) 作为级数和的上界。 -/ theorem sumLeAdd_3 {x β γ : ℝ≥0∞} {n₀ : ℕ} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((n₀ * (B w + C w) : ℕ) : ℝ≥0∞) ≤ n₀ * (β + γ) := by
  calc ∑' w, x ^ w * ((n₀ * (B w + C w) : ℕ) : ℝ≥0∞)
        = n₀ * (∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ n₀ * (β + γ) := by gcongr
/-- 估计 ((T ^ s : ℕ) : ℝ≥0∞) * β 的上界。 -/ theorem powLeNcard {α : Type} {x β : ℝ≥0∞} (S : ℕ → Set α) (hfin : ∀ w, (S w).Finite) (T s : ℕ)
    (hS : β ≤ ∑' w, x ^ w * countA (S w)) :
    ((T ^ s : ℕ) : ℝ≥0∞) * β ≤ ∑' w, x ^ w * (((S w).ncard * (T + 1) ^ s : ℕ) : ℝ≥0∞) := by
  calc ((T ^ s : ℕ) : ℝ≥0∞) * β ≤ ((T ^ s : ℕ) : ℝ≥0∞) * ∑' w, x ^ w * countA (S w) := by gcongr
    _ = ∑' w, x ^ w * (countA (S w) * ((T ^ s : ℕ) : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring
    _ ≤ ∑' w, x ^ w * (((S w).ncard * (T + 1) ^ s : ℕ) : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, ncardEqCount (hfin w)]
        gcongr
        exact Nat.le_succ T
/-- 证明所列各项幂条件。 -/ theorem logBound_107 {s g n₀ c' : ℕ} (hs : 0 < s) (hg : 0 < g) (hn₀ : 0 < n₀)
    (hc' : 100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c') :
    n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) * 2 < 2 ^ c' ∧ 14 * s ≤ 2 ^ (2 * c') := by
  refine ⟨?_, ?_⟩
  · have e1 : (208 * g * s ^ 3) ^ s = 208 ^ s * (g * s ^ 3) ^ s := by rw [mul_assoc, mul_pow]
    have e2 : (2000 * g * s ^ 3) ^ s = 2000 ^ s * (g * s ^ 3) ^ s := by rw [mul_assoc, mul_pow]
    rw [e2] at hc'
    rw [e1]
    calc n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 ^ s * (g * s ^ 3) ^ s)) * 2
          = n₀ * (g * s ^ 3) ^ s * (2 * (112 * s + 4 * s * 8 ^ s) * 208 ^ s) := by ring
      _ ≤ n₀ * (g * s ^ 3) ^ s * (100 * 2000 ^ s) := Nat.mul_le_mul_left _ (addLeFactorial s)
      _ = 100 * n₀ * (2000 ^ s * (g * s ^ 3) ^ s) := by ring
      _ < 2 ^ c' := hc'
  · have h1 : 2000 * g * s ^ 3 ≤ (2000 * g * s ^ 3) ^ s := Nat.le_self_pow hs.ne' _
    have h2 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
    have h3 : 2 ^ c' ≤ 2 ^ (2 * c') := Nat.pow_le_pow_right two_pos (by omega)
    calc 14 * s ≤ 2000 * g * s ^ 3 := by nlinarith
      _ ≤ (2000 * g * s ^ 3) ^ s := h1
      _ ≤ 100 * n₀ * (2000 * g * s ^ 3) ^ s := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ c' := hc'.le
      _ ≤ 2 ^ (2 * c') := h3
end Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeftTheory
end
end

/- P.M13545 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP MvPowerSeriesCond
namespace ValFilter2
variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)
/-- 证明集合的有限性。 -/ theorem subsetMap (y : ℕ) : {b : Fin s × Fin m →₀ ℕ | FinsuppWeightCond p l y w₀ b ∧ ¬ FinsuppWeightCond p l (y - 1) w₀ b}.Finite :=
  (finsuppBd2 s m w₀).subset fun _ h => h.1.2.1
/-- 证明集合的有限性。 -/ theorem finsuppLeNatAbs (e : (Fin s → ℤ) × Fin s) : {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
    (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p e.2) b}.Finite :=
  (finsuppBd2 s m w₀).subset fun _ h => h.1
/-- 用和定义 addEqMin。 -/ def addEqMin (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (subsetMap p m l w₀ y).toFinset
/-- 由 piFinset 构造 box。 -/ def box (s w₀ : ℕ) : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
/-- 由 box 构造 valuationCondIff。 -/ def valuationCondIff (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (box s w₀ ×ˢ Finset.univ).sigma fun e => (finsuppLeNatAbs p m l c w₀ e).toFinset
variable {m l c w₀}
/-- 证明 e ∈ box s w₀。 -/ theorem piGtIcc {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) : e ∈ box s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((finsuppBound_3 (unfoldLeMulOfPosLeftLe i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega
/-- 将左端的有限和写成右端的有限支撑和。 -/ theorem sumEqNcard_3 (F : ℕ → ℕ) : ∑ x ∈ addEqMin p m l c w₀ s, F x.1 =
    ∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | FinsuppWeightCond p l y w₀ b ∧ ¬ FinsuppWeightCond p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), addEqMin, Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (subsetMap p m l w₀ y), ← smul_eq_mul, ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (mulLeMulOfNonnegRightAddLeAddLeft p l (by omega) (oneLePowOut p l hb.2.1))
/-- 将左端的有限和写成右端的有限支撑和。 -/ theorem finsuppLeNatAbs_2 (F : ℕ) : ∑ _x ∈ valuationCondIff p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard * F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := box s w₀), valuationCondIff, Finset.sum_sigma, Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (finsuppLeNatAbs p m l c w₀ (e, i)), Finset.sum_const, smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact piGtIcc p hb hb'
end ValFilter2
open ValFilter2
/-- 证明条件 NcardCondCardCondCond p K。 -/ theorem primeCharP_14 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], NcardCondCardCondCond p K := by
  classical
  intro p _ K _ _ splittingFieldAux twistAux hLog arithmeticEffectiveForm_62 boundsAux hconstAux_2 cardCond_61 s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := boundsAux s g (Fintype.card B * H) l c' hs hg (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have pSL : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose specCommRingCat_9 hLogNonneg_2 mat954 using fun β h => splittingFieldAux s g H m R Φ _ _ (𝒯.E β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → mvPolyWittVector_2 R s m, ∀ β h, η β = specCommRingCat_9 β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else specCommRingCat_9 β h, fun β h => dif_neg h⟩
  have hSubset2 : {b : Fin s × Fin m →₀ ℕ | FinsuppWeightCond p l c w₀ b}.Finite := (finsuppBd2 s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => existsLinearMapSucc 𝒯 η (l * p ^ m) (𝒯.rk β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (hSubset2.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K] mvPolyWittVector_2 R s m, ∀ β u, E β u =
      rootInlBound p K 𝒯 η (l * p ^ m) (aevalEq_39 K hSubset2.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.rk β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ aevalEq_39 K hSubset2.toFinset (p ^ m) (𝒯.ξ 𝒯.root), fun β u => (hL β _).symm⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → mvPolyWittVector_2 R s m →ₗ[R] mvPolyWittVector_2 R s m, ∀ β e Q,
      Z β e Q = aevalInlEq p R m e.1 e.2 (aevalAux_8 p (𝒯.ξ β) (𝒯.finIdx β) (l * p ^ m) Q) :=
    ⟨fun β e => (aevalInlEq p R m e.1 e.2).toLinearMap ∘ₗ LinearMap.mulLeft R (C ((∏ i, 𝒯.finIdx β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v : mvPolyWittVector_2 R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let ValH := fun u β => (∀ b ∈ (E β u).support, FinsuppWeightCond p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.rk β' < 𝒯.rk β → ValH u β') → PolyH (analyticAtMatrix p) w₀ (E β u) ∧
      (∀ y ≥ c, ∀ b, FinsuppWeightCond p l y w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, FinsuppWeightCond p l c w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := aevalEqEq_38 K Φ hSubset2.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, rootEq]
      exact ⟨fun b hb => (hSubset2.mem_toFinset.1 (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1, fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e1, e2⟩ := twistAux s H m g l c w₀ _ R Φ (𝒯.pos β) _ _ (η β) _ (mulEqOne_32 Φ (𝒯.E β h))
        (spaceMembership Φ _ hg) (spaceMembership_2 Φ _ hg) (by simpa only [hη β h, hi] using hLogNonneg_2 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, depthEqInlBound 𝒯 η _ _ h, ← hE]
      refine ⟨e1, fun y hy b hb => Φ.mono (addLePow_42 (lt.trans_le (𝒯.finrankBound_2 β)) hy) (e2 y hy b hb),
        fun b hb => Φ.mono ?_ (e2 c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.rk β < r → (∀ β', 𝒯.rk β' < r → ∀ x ∈ addEqMin p m l c w₀ s, (E β' u).coeff x.2 = 0) → ValH u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ hvAux
      obtain ⟨p1, -, p3A⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => hvAux β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, FinsuppWeightCond p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, y1A, y2, hRLeY⟩ := submodLeZMod p l (p1 b hb) hn
        exact mem_support_iff.1 hb (hvAux β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨y1A, y2⟩, (Set.Finite.mem_toFinset _).2 hRLeY⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact p3A b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : ValH u β) => hLog s H m l c w₀ _ R Φ (𝒯.ξ β) (𝒯.finIdx β) _ (𝒯.inv β) h.1 h.2
  have small : ∀ u β, ValH u β → ∀ b, (aevalAux_8 p (𝒯.ξ β) (𝒯.finIdx β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.F (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (addLePow_29 (𝒯.finrankBound_2 β) hs hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := hconstAux_2 _ R (B × (addEqMin p m l c w₀ s ⊕ valuationCondIff p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.rk n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.F (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m) fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.fin _).1)
    (by
      rintro ⟨β, x | x⟩ u hvAux
      · obtain ⟨x1, x2Aux⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx => hvAux (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x1).1.le _ ((Set.Finite.mem_toFinset _).1 x2Aux).1
      · have := (arithmeticEffectiveForm_62 s m R x.1.1.1 x.1.1.2 _).2.1 _ (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.finrankBound_2 β))
          fun β'' h' x hx => hvAux (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← hZImpl] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hSubset2]
      refine lt_of_le_of_lt ?_ hw
      rw [← sumEqNcard_3 p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s, ← finsuppLeNatAbs_2 p, Fintype.sum_prod_type,
        mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort (addEqMin p _ l _ w₀ s),
        ← Finset.sum_coe_sort (valuationCondIff p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact powBoundAux_490 hs hg pSL (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, ValH u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.finrankBound_2 β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := powBoundAux_280 p l (hSubset2.mem_toFinset.1 a.2)
  refine ⟨linearCombinationMonom K _ _ u, fun β => aevalAux_8 p (𝒯.ξ β) (𝒯.finIdx β) (l * p ^ m) (E β u), valueNeZero_115 K _ _ u0,
    powMemAdd K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀, fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((hSubset2.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (arithmeticEffectiveForm_62 s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨piGtIcc p h₁ (not_le.1 hlt), Finset.mem_univ _⟩, (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (hZImpl β (e, i₀) (E β u))).symm.trans h₂)
  · rw [addEqEval K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.subMemL 𝒯.root),
      cardCond_61 s g H m (l * p ^ m) B R Φ 𝒯 η (fun β h => by rw [hη β h]; exact mat954 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl
end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M08237 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open scoped ENNReal
/-- 给出单项式权重的等价表达式。 -/ theorem finsuppEqMul_3 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (analyticAtMatrix p) (Finsupp.equivFunOnFinite.symm a) = p * WVD.ProjH.wt (WVD.wittVector_10 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • analyticAtMatrix p v) (fun _ => zero_smul ℕ _), WVD.ProjH.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, analyticAtMatrix, WVD.wittVector_10, pow_succ]
  ring
/-- 给出单项式权重的等价表达式。 -/ theorem finsuppEqMul_4 (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a) = p * WVD.ProjH.wt (WVD.wittVector_8 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • mvPolynomialWittVector_3 p i v) (fun _ => zero_smul ℕ _), WVD.ProjH.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, mvPolynomialWittVector_3, WVD.wittVector_8]
  split_ifs <;> ring
/-- 给出 eNNReal_3 的计算公式。 -/ theorem finsuppEq_50 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    eNNReal_3 p (m := m + 1) x A =
      WVD.eNNRealLeMetric (n := s) (m := m) (x ^ p) (WVD.wittVector_10 p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold eNNReal_3 WVD.eNNRealLeMetric
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, finsuppEqMul_3, pow_mul]
  · simp only [h, ↓reduceIte]
/-- 证明给定的维特向量界。 -/ theorem finsuppWeight_14 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * eNNReal_3 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      2 * 2 ^ h * eNNReal_3 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [finsuppEq_50, finsuppEq_50, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WVD.eNNRealLeMetric ((z ^ p) ^ 2) (WVD.wittVector_10 p)
        (fun a => K < Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WVD.eNNRealLeMetric ((z ^ p) ^ 2) (WVD.wittVector_10 p) (fun a => 2 * u * p ^ m < a.wt (WVD.wittVector_8 p i)) := by
        gcongr
        refine WVD.Count.sumLeSumOfSubsetOfNonnegLogNonnegLe _ _ fun a ha => ?_
        rw [finsuppEqMul_4] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WVD.mat88 hp hz' hh i
/-- 证明给定的维特向量界。 -/ theorem finsuppWeight_16 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * eNNReal_3 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with ratFunc_83
  have hz2 : z ^ 2 = x := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := finsuppWeight_14 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := eNNReal_3 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (mvPolynomialWittVector_3 p i) b)
  set Z := eNNReal_3 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hNeA : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right hNeA hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring
end Arithmetic.submoduleMatrix.elim2
/-- 证明条件 ENNRealENNRealCond_3。 -/ theorem Arithmetic.submoduleMatrix.elim2.primeArith_3 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_3 p := by
  intro p _ s l x _ _ _ hx i y
  refine Arithmetic.submoduleMatrix.elim2.finsuppWeight_16 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
end
end
