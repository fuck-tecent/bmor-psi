import Conjectures.Goldbach.AlreadSumProduct.SizeArithmetic
import Conjectures.Goldbach.AlreadSumProduct.EtaleCharts3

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

/-! 由切空间的基或低高度关系得到高度界。利用极小多项式描述代数扩张。 -/

/- P.M50398 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer NatDegreeCoeffCond supportCoeff)
open Fintype (card)
namespace NumIntCastDenIntCastTheory
/-- 给出 AbcStatement.ht x 的等价表达式。 -/ theorem abcStatementEqLog (x : ℚ) : AbcStatement.ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [AbcStatement.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
/-- 证明所列各项指数函数条件。 -/ theorem numLeExp_3 (q : ℚ) {H : ℝ} (h : AbcStatement.ht q ≤ H) :
    (q.num.natAbs : ℝ) ≤ Real.exp H ∧ (q.den : ℝ) ≤ Real.exp H := by
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le q.den_pos (le_max_right _ _)
  have hm : ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ Real.exp H := by
    rw [← Real.exp_log hpos, ← abcStatementEqLog]
    exact Real.exp_le_exp.mpr h
  exact ⟨le_trans (by exact_mod_cast le_max_left _ _) hm, le_trans (by exact_mod_cast le_max_right _ _) hm⟩
/-- 证明 W.support.card ≤ (D + 1) ^ card ι。 -/ theorem supportLeTotalDegree {ι R : Type} [Fintype ι] [CommSemiring R] (W : MvPolynomial ι R) {D : ℕ}
    (hW : W.totalDegree ≤ D) : W.support.card ≤ (D + 1) ^ card ι := by
  classical
  have hle : ∀ α ∈ W.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le (((Arithmetic.submoduleMatrix.NumberFieldSide.sumBound_20 α i).trans (le_totalDegree hα)).trans hW)
  calc W.support.card ≤ (Finset.univ : Finset (ι → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => if h : α i < D + 1 then ⟨α i, h⟩ else 0)
          (fun _ _ => Finset.mem_univ _) ?_
        intro α hα β hβ hαβ
        ext i
        have := congrFun hαβ i
        simp only [hle α hα i, hle β hβ i, ↓reduceDIte, Fin.mk.injEq] at this
        exact this
    _ = (D + 1) ^ card ι := by simp
/-- 证明 AbcStatement.ht (n : ℚ) ≤ Real.log B。 -/ theorem abcStatementLeLog (n : ℤ) (B : ℕ) (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : AbcStatement.ht (n : ℚ) ≤ Real.log B := by
  rw [abcStatementEqLog, Rat.num_intCast, Rat.den_intCast]
  have hmax : max n.natAbs 1 ≤ B := max_le hn hB
  have hpos : (0 : ℝ) < ((max n.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
  exact Real.log_le_log hpos (by exact_mod_cast hmax)
/-- 选取 N 等，使所列约束同时成立。 -/ theorem mvPolyEqTotalDegree_2 {ι : Type} [Fintype ι] (W : MvPolynomial ι ℚ) (n D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hι : card ι ≤ n) (hW : W.totalDegree ≤ D) (hRkE : ∀ α, AbcStatement.ht (W.coeff α) ≤ H) :
    ∃ (N : ℕ) (leSuccExacts : MvPolynomial ι ℤ), 0 < N ∧ MvPolynomial.map (Int.castRingHom ℚ) leSuccExacts = C (N : ℚ) * W ∧
      leSuccExacts.totalDegree ≤ D ∧ (supportCoeff leSuccExacts : ℝ) ≤ Real.exp (((D + 1) ^ n + 1) * (H + 1)) := by
  classical
  set N : ℕ := ∏ α ∈ W.support, (W.coeff α).den with hN
  have hNpos : 0 < N := Finset.prod_pos fun α _ => (W.coeff α).den_pos
  have hdvd : ∀ α ∈ W.support, (W.coeff α).den ∣ N := fun α hα => Finset.dvd_prod_of_mem _ hα
  set c : (ι →₀ ℕ) → ℤ := fun α => ((N / (W.coeff α).den : ℕ) : ℤ) * (W.coeff α).num with hCEqAdd
  have hc : ∀ α ∈ W.support, (c α : ℚ) = N * W.coeff α := by
    intro α hα
    simp only [hCEqAdd]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd α hα) (by exact_mod_cast (W.coeff α).den_nz)]
    conv_rhs => rw [← Rat.num_div_den (W.coeff α)]
    ring
  have hAddLeC_2 : ∀ α ∈ W.support, ((c α).natAbs : ℝ) ≤ N * Real.exp H := by
    intro α hα
    have h1 : (c α).natAbs ≤ N * (W.coeff α).num.natAbs := by
      simp only [hCEqAdd, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    calc ((c α).natAbs : ℝ) ≤ ((N * (W.coeff α).num.natAbs : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ N * Real.exp H := by
        push_cast
        exact mul_le_mul_of_nonneg_left (numLeExp_3 _ (hRkE α)).1 (Nat.cast_nonneg _)
  set S := W.support.card with hS
  have hNle : (N : ℝ) ≤ Real.exp (S * H) := by
    rw [hN, Nat.cast_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun α _ => (numLeExp_3 _ (hRkE α)).2
  have hSP : (S : ℝ) ≤ ((D : ℝ) + 1) ^ n := by
    have h1 : S ≤ (D + 1) ^ n :=
      (supportLeTotalDegree W hW).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hι)
    exact_mod_cast h1
  refine ⟨N, ∑ α ∈ W.support, monomial α (c α), hNpos, ?_, ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [W.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [map_monomial, C_mul_monomial, eq_intCast, hc α hα]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hα).trans hW)
  · have hl1Aux : (supportCoeff (∑ α ∈ W.support, monomial α (c α)) : ℝ) ≤ ∑ α ∈ W.support, ((c α).natAbs : ℝ) := by
      have := Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffBound W.support fun α => monomial α (c α)
      simp only [Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffLeNatAbs] at this
      exact_mod_cast this
    set P : ℝ := ((D : ℝ) + 1) ^ n with hP
    calc (supportCoeff (∑ α ∈ W.support, monomial α (c α)) : ℝ) ≤ ∑ α ∈ W.support, ((c α).natAbs : ℝ) := hl1Aux
      _ ≤ ∑ α ∈ W.support, (N : ℝ) * Real.exp H := Finset.sum_le_sum hAddLeC_2
      _ = S * (N * Real.exp H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp P * (Real.exp (P * H) * Real.exp H) := by
        have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
        have h1 : (S : ℝ) ≤ Real.exp P := hSP.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp P))
        have h2 : (N : ℝ) ≤ Real.exp (P * H) :=
          hNle.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSP hH))
        gcongr
      _ = Real.exp (P + P * H + H) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((P + 1) * (H + 1)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
/-- 估计 Real.exp ((S + 1) * (H + 1)) 的上界。 -/ theorem expLePow_10 {X : ℕ} (hX : 2 ≤ X) (S g D : ℕ) (H : ℝ) (hH : H ≤ g * (1 + D * Real.log X)) :
    Real.exp ((S + 1) * (H + 1)) ≤ X ^ ((S + 1) * (g + 1) * (D + 2)) := by
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hXPos : (0 : ℝ) < X := by linarith
  set l := Real.log (X : ℝ) with hl
  have hl2Aux : Real.log 2 ≤ l := Real.log_le_log (by norm_num) hX'
  have hl1Aux : (1 : ℝ) ≤ 2 * l := by linarith [Real.log_two_gt_d9]
  have hAlgNeZero : (0 : ℝ) ≤ l := by linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hkeyAux : H + 1 ≤ ((g : ℝ) + 1) * ((D : ℝ) + 2) * l := by
    have h1 : (g : ℝ) * (1 + D * l) ≤ g * (2 * l + D * l) := by
      apply mul_le_mul_of_nonneg_left _ hg; linarith
    nlinarith
  have hS : (0 : ℝ) ≤ (S : ℝ) + 1 := by positivity
  calc Real.exp ((S + 1) * (H + 1)) ≤ Real.exp ((((S + 1) * (g + 1) * (D + 2) : ℕ) : ℝ) * l) := by
        apply Real.exp_le_exp.mpr
        push_cast
        calc ((S : ℝ) + 1) * (H + 1) ≤ ((S : ℝ) + 1) * (((g : ℝ) + 1) * ((D : ℝ) + 2) * l) :=
              mul_le_mul_of_nonneg_left hkeyAux hS
          _ = _ := by ring
    _ = (X : ℝ) ^ ((S + 1) * (g + 1) * (D + 2)) := by
        rw [Real.exp_nat_mul, hl, Real.exp_log hXPos]
/-- 归纳得 2 * n ≤ 2 ^ n。 -/ theorem mulLePow_11 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : 1 ≤ k := hk
      have h2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) this
      rw [pow_succ]; omega
/-- 证明 1000 * (a + 1) = dimA a 1 等条件。 -/ theorem addEqDim (a : ℕ) : 1000 * (a + 1) = dimA a 1 ∧ dimA a 2 = dimA a 1 * dimA a 1 ∧
    dimA a 3 = dimA a 1 * dimA a 2 := by
  refine ⟨by simp [dimA], by simp [dimA, pow_two], by simp [dimA, pow_succ]; ring⟩
/-- 证明 2 ^ k ≤ size L。 -/ theorem powLeSize_2 {k L : ℕ} (h : k ≤ 2 ^ L) : 2 ^ k ≤ size L :=
  Nat.pow_le_pow_right (by norm_num) h
/-- 以 X ^ size (L + dimA a 2) 作为左端的上界。 -/ theorem sizeBound_19 {a L X n : ℕ} (hX : 2 ≤ X) (hn : n ≤ a) :
    n * (size (L + dimA a 2 + dimA a 1 + dimA a 1) + 1) ^ n ≤ X ^ size (L + dimA a 2) := by
  obtain ⟨hc1, hc2Aux, -⟩ := addEqDim a
  set c1 := dimA a 1
  set c2 := dimA a 2
  set hLNonneg := L + c2
  set U := 2 ^ (hLNonneg + c1 + c1) with hU
  have extAux : 2 ≤ U := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ U := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : size (hLNonneg + c1 + c1) + 1 ≤ 2 ^ (U + 1) := by
    show 2 ^ U + 1 ≤ 2 ^ (U + 1)
    rw [pow_succ]; have h0 := @Nat.one_le_two_pow U; omega
  have h2 : n * (size (hLNonneg + c1 + c1) + 1) ^ n ≤ 2 ^ n * (2 ^ (U + 1)) ^ n :=
    Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left h1 n)
  have h3 : 2 ^ n * (2 ^ (U + 1)) ^ n = 2 ^ ((U + 2) * n) := by
    rw [← pow_mul, ← pow_add, show n + (U + 1) * n = (U + 2) * n by ring]
  have hU2Impl : U + 2 ≤ 2 ^ (hLNonneg + c1 + c1 + 1) := by rw [pow_succ]; omega
  have h4 : (U + 2) * n ≤ 2 ^ (hLNonneg + c1 + c1 + 1 + a) := by
    rw [pow_add]; exact Nat.mul_le_mul hU2Impl (hn.trans Nat.lt_two_pow_self.le)
  have hL0Aux : hLNonneg + c1 + c1 + 1 + a ≤ 2 ^ hLNonneg := by
    have h5 := mulLePow_11 hLNonneg
    have : c1 + c1 + 1 + a ≤ c2 := by rw [hc2Aux]; nlinarith
    omega
  calc n * (size (hLNonneg + c1 + c1) + 1) ^ n ≤ 2 ^ ((U + 2) * n) := h2.trans_eq h3
    _ ≤ 2 ^ size hLNonneg := Nat.pow_le_pow_right (by norm_num)
        (h4.trans (powLeSize_2 hL0Aux))
    _ ≤ X ^ size hLNonneg := Nat.pow_le_pow_left hX (size hLNonneg)
/-- 证明 x + 1 ≤ 2 ^ (k + 1)。 -/ theorem addLePow_164 {x k : ℕ} (h : x ≤ 2 ^ k) : x + 1 ≤ 2 ^ (k + 1) := by
  rw [pow_succ]; have := @Nat.one_le_two_pow k; omega
/-- 证明关于 expBd8 的条件。 -/ theorem expBd8 {a L : ℕ} (G : ℕ → ℕ) (hALeL : a ≤ L) (hG : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81)) :
    let D := size (L + dimA a 2 + dimA a 1 + dimA a 1)
    let e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2)
    D ≤ e ∧ e + e * size (L + dimA a 2) ≤ size (L + dimA a 3) := by
  intro D e
  obtain ⟨hc1, hc2Aux, hc3⟩ := addEqDim a
  set c1 := dimA a 1
  set c2 := dimA a 2
  set c3A := dimA a 3
  set hLNonneg := L + c2
  generalize hBall2 : (a + 11) ^ (2 * 81) = E at hG
  set U := 2 ^ (hLNonneg + c1 + c1) with hU
  have hDU : D = 2 ^ U := rfl
  have presheaf2 : hLNonneg + c1 + c1 ≤ U := Nat.lt_two_pow_self.le
  have hU2Impl : 2 ≤ U := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ U := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hUD : U ≤ D := hDU ▸ Nat.lt_two_pow_self.le
  have hD1 : D + 2 ≤ 2 ^ (U + 1) := by
    rw [hDU, pow_succ]
    have : 2 ≤ 2 ^ U := hDU ▸ (hU2Impl.trans hUD)
    omega
  have hF1Aux : (D + 1) ^ (a + 1) + 1 ≤ 2 ^ ((U + 1) * (a + 1) + 1) := by
    refine addLePow_164 ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hE : a + D + 2 ≤ 2 ^ (U + 1) := by
    rw [hDU, pow_succ]
    have : a + 2 ≤ 2 ^ U := hDU ▸ (by omega : a + 2 ≤ D)
    omega
  have hMap_2 : G D + 1 ≤ 2 ^ ((U + 1) * E + 1) := by
    refine addLePow_164 ((hG D).trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hE _
  have hS : 1 + size hLNonneg ≤ 2 ^ (U + 1) := by
    rw [add_comm]
    refine addLePow_164 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hU.ge
  have hEV : a + E + 5 ≤ 2 ^ (162 * (a + 11) + 1) := by
    have h1 : E ≤ 2 ^ (162 * (a + 11)) := by
      rw [← hBall2]
      calc (a + 11) ^ (2 * 81) ≤ (2 ^ (a + 11)) ^ (2 * 81) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (162 * (a + 11)) := by rw [← pow_mul, show (a + 11) * (2 * 81) = 162 * (a + 11) by ring]
    clear hBall2
    have h2 : a + 5 ≤ 2 ^ (162 * (a + 11)) := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) (by omega : a + 11 ≤ 162 * (a + 11)))
      exact (by omega : a + 5 ≤ a + 11).trans Nat.lt_two_pow_self.le
    rw [pow_succ]; omega
  have hQ : (U + 1) * (a + E + 5) ≤ 2 ^ (L + c3A) := by
    have h1 : U + 1 ≤ 2 ^ (hLNonneg + c1 + c1 + 1) := addLePow_164 hU.le
    have h2 : hLNonneg + c1 + c1 + 1 + (162 * (a + 11) + 1) ≤ L + c3A := by
      have : c2 + c1 + c1 + 1 + (162 * (a + 11) + 1) ≤ c3A := by
        rw [hc3, hc2Aux]; nlinarith
      simp only [hLNonneg]; linarith
    calc (U + 1) * (a + E + 5) ≤ 2 ^ (hLNonneg + c1 + c1 + 1) * 2 ^ (162 * (a + 11) + 1) := Nat.mul_le_mul h1 hEV
      _ = 2 ^ (hLNonneg + c1 + c1 + 1 + (162 * (a + 11) + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (L + c3A) := Nat.pow_le_pow_right (by norm_num) h2
  have he : e ≤ 2 ^ ((U + 1) * (a + 1) + 1) * 2 ^ ((U + 1) * E + 1) * 2 ^ (U + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul hF1Aux hMap_2) hD1
  refine ⟨?_, ?_⟩
  · have h1 : 1 ≤ (D + 1) ^ (a + 1) + 1 := by omega
    have h2 : 1 ≤ G D + 1 := by omega
    calc D ≤ 1 * 1 * (D + 2) := by omega
      _ ≤ e := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
  · calc e + e * size hLNonneg = e * (1 + size hLNonneg) := by ring
      _ ≤ 2 ^ ((U + 1) * (a + 1) + 1) * 2 ^ ((U + 1)          * E + 1) * 2 ^ (U + 1) * 2 ^ (U + 1) :=
          Nat.mul_le_mul he hS
      _ = 2 ^ ((U + 1) * (a + E + 3) + 2) := by
          ring
      _ ≤ 2 ^ (2 ^ (L + c3A)) := Nat.pow_le_pow_right     (by norm_num) (by nlinarith)
      _ = size (L + c3A) := rfl
end NumIntCastDenIntCastTheory
end Arithmetic.V.SharpForm
end
end

/- P.M34678 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer NatDegreeCoeffCond supportCoeff)
open Fintype (card)
namespace DualCondLiftCondCond_2
open NumIntCastDenIntCastTheory
variable {K μ : Type} [Field K] [CharZero K]
/-- 取值为 ∑ m, (A i m : K) * y m。 -/ def natDeg {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) : K := ∑ m, (A i m : K) * y m
/-- 取值为 ∑ m, C (A i m) * X m。 -/ def mvPolyAux_55 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (i : ι) : MvPolynomial μ ℤ := ∑ m, C (A i m) * X m
omit [CharZero K] in
/-- 证明 aeval y (mvPolyAux_55 A i) = natDeg A y i。 -/ theorem aevalEq_813 {ι : Type} [Fintype μ] (A : ι → μ → ℤ) (y : μ → K) (i : ι) :
    aeval y (mvPolyAux_55 A i) = natDeg A y i := by
  simp [mvPolyAux_55, natDeg, map_sum]
/-- 证明整性。 -/ theorem isIntegralAdjoin_19 {ι : Type} {S : Subalgebra ℚ K} {w : ι → K} (hw : ∀ i, IsIntegral S (w i)) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (Set.range w)) : IsIntegral S x := by
  have hle : Algebra.adjoin ℚ (Set.range w) ≤ (integralClosure S K).restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff S K).2 (hw i)
  exact (mem_integralClosure_iff S K).1 (hle hx)
/-- 选取 r 等，使所列约束同时成立。 -/ theorem mvPNeEval3 [Fintype μ] (y : μ → K) (D : ℕ)
    (hrel : ∀ (ι : Type) [Fintype ι] (A : ι → μ → ℤ), card ι ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ card μ) →
      ¬ AlgebraicIndependent ℚ (natDeg A y) → ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧
        P.totalDegree ≤ D ∧ aeval (fun o : Option {i // i ≠ j} => o.elim (natDeg A y j) fun i => natDeg A y i) P = 0) :
    ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
      AlgebraicIndependent ℚ (natDeg A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (natDeg A y))) (y m) := by
  classical
  suffices key : ∀ (n : ℕ) (A : Fin n → μ → ℤ), n ≤ card μ → (∀ i m, |A i m| ≤ (D + 1) ^ (card μ - n)) →
      (∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (natDeg A y))) (y m)) →
      ∃ (r : ℕ) (A : Fin r → μ → ℤ), r ≤ card μ ∧ (∀ i m, |A i m| ≤ (D + 1) ^ card μ) ∧
        AlgebraicIndependent ℚ (natDeg A y) ∧ ∀ m, IsIntegral (Algebra.adjoin ℚ (Set.range (natDeg A y))) (y m) by
    let e := Fintype.equivFin μ
    refine key (card μ) (fun i m => if e.symm i = m then 1 else 0) le_rfl (fun i m => ?_) (fun m => ?_)
    · split_ifs <;> simp
    · refine Arithmetic.V.EffectiveForm.CardAbs.MonotoneFamCond.isIntegralAux_3 (Algebra.subset_adjoin ⟨e m, ?_⟩)
      simp [natDeg]
  intro n
  induction n with
  | zero =>
    intro A _ _ hint
    exact ⟨0, A, Nat.zero_le _, fun i => i.elim0, algebraicIndependent_empty_type, hint⟩
  | succ n ih =>
    intro A hn hA hint
    have hpowA : ∀ k, k ≤ card μ → ((D : ℤ) + 1) ^ (card μ - k) ≤ (D + 1) ^ card μ := fun k _ =>
      pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
    by_cases hind : AlgebraicIndependent ℚ (natDeg A y)
    · exact ⟨n + 1, A, hn, fun i m => (hA i m).trans (hpowA _ hn), hind, hint⟩
    obtain ⟨j, P, hP0, hdAux, hPe⟩ :=
      hrel (Fin (n + 1)) A (by simpa using hn) (fun i m => (hA i m).trans (hpowA _ hn)) hind
    obtain ⟨c, hComputableGt, hc⟩ := Arithmetic.V.EffectiveForm.CardAbs.infiniteOfInjective_3 Arithmetic.V.EffectiveForm.CardAbs.pushNotAux_23 ℚ K
      {i // i ≠ j} (natDeg A y j) (fun i => natDeg A y i) P D hP0 hdAux hPe
    have hcard : card {i : Fin (n + 1) // i ≠ j} = n := by simp [Fintype.card_subtype_compl]
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
    let A' : Fin n → μ → ℤ := fun k m => A (e k) m - c (e k) * A j m
    have hform : ∀ k, natDeg A' y k = natDeg A y (e k) - (c (e k) : K) * natDeg A y j := by
      intro k
      simp only [natDeg, A', Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    refine ih A' (by omega) (fun k m => ?_) (fun m => ?_)
    · have h1 := hA (e k) m
      have h2 := hA j m
      have hc' : (c (e k) : ℤ) ≤ D := by exact_mod_cast hComputableGt _
      rw [show card μ - n = (card μ - (n + 1)) + 1 by omega, pow_succ]
      calc |A (e k) m - c (e k) * A j m| ≤ |A (e k) m| + |(c (e k) : ℤ) * A j m| := abs_sub _ _
        _ = |A (e k) m| + c (e k) * |A j m| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ ((D : ℤ) + 1) ^ (card μ - (n + 1)) + D * ((D : ℤ) + 1) ^ (card μ - (n + 1)) :=
          (add_le_add) h1 (mul_le_mul hc' h2 (abs_nonneg _) (Nat.cast_nonneg _))
        _ = ((D : ℤ) + 1) ^ (card μ - (n + 1)) * (D + 1) := by ring
    · have hsetAux : Set.range (natDeg A' y) =
          Set.range fun i : {i // i ≠ j} => natDeg A y i - (c i : K) * natDeg A y j := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨e k, (hform k).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨e.symm i, by rw [hform]; simp⟩
      have hj : IsIntegral (Algebra.adjoin ℚ (Set.range (natDeg A' y))) (natDeg A y j) := by
        rw [hsetAux]
        exact hc
      have hallAux : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range (natDeg A' y))) (natDeg A y i) := by
        intro i
        by_cases hij : i = j
        · subst hij
          exact hj
        · have hi : natDeg A y i = natDeg A' y (e.symm ⟨i, hij⟩) + (c ⟨i, hij⟩ : K) * natDeg A y j := by
            rw [hform]
            simp
          rw [hi]
          refine (Arithmetic.V.EffectiveForm.CardAbs.MonotoneFamCond.isIntegralAux_3
            (Algebra.subset_adjoin (Set.mem_range_self _))).add (IsIntegral.mul ?_ hj)
          exact Arithmetic.V.EffectiveForm.CardAbs.MonotoneFamCond.isIntegralAux_3 (natCast_mem _ _)
      exact Arithmetic.V.EffectiveForm.CardAbs.MonotoneFamCond.isIntegralAux_5
        (fun x hx => isIntegralAdjoin_19 hallAux hx) (hint m)
/-- 选取 j 等，使所列约束同时成立。 -/ theorem jNotMemAlgIndependent {ι : Type} [Fintype ι] (w : ι → K) (hw : ¬ AlgebraicIndependent ℚ w) :
    ∃ (j : ι) (S : Finset ι), j ∉ S ∧ AlgebraicIndependent ℚ (fun i : S => w i) ∧
      IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : S => w i)) (w j) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset ι)).filter fun S : Finset ι => AlgebraicIndependent ℚ (fun i : S => w i))
    Finset.card ⟨(∅ : Finset ι), Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hw (hS.comp (fun i => (⟨i, h i⟩ : S)) fun i i' hii => by simpa using congrArg Subtype.val hii)
  refine ⟨j, S, hj, hS, ?_⟩
  by_contra htrAux
  have hopt := (hS.option_iff_transcendental (w j)).2 htrAux
  have hinAux : ∀ i : (insert j S : Finset ι), (i : ι) ∉ S → (i : ι) = j := fun i h => by
    rcases Finset.mem_insert.1 i.2 with h1 | h1
    · exact h1
    · exact absurd h1 h
  let f : ↥(insert j S) → Option S := fun i => if h : (i : ι) ∈ S then some ⟨i, h⟩ else none
  have hf : Function.Injective f := by
    intro i i' hii
    by_cases h : (i : ι) ∈ S
    · by_cases h' : (i' : ι) ∈ S
      · simp only [f, h, h', ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hii
        exact Subtype.ext hii
      · simp [f, h, h'] at hii
    · by_cases h' : (i' : ι) ∈ S
      · simp [f, h, h'] at hii
      · exact Subtype.ext ((hinAux i h).trans (hinAux i' h').symm)
  have hinsImpl : AlgebraicIndependent ℚ (fun i : (insert j S : Finset ι) => w i) := by
    convert hopt.comp f hf using 1
    funext i
    simp only [Function.comp, f]
    split_ifs with h
    · rfl
    · simp [hinAux i h]
  have := hmax _ hinsImpl
  rw [Finset.card_insert_of_notMem hj] at this
  omega
/-- 证明所给表示的规模界。 -/ theorem sizedAux {X L L' : ℕ} {σ R : Type} [CommRing R] {y : σ → R} {f : R} (hX : 2 ≤ X) (hL : L ≤ L')
    (h : Sized X L y f) : Sized X L' y f := by
  obtain ⟨P, hP0, hP, hPe⟩ := h
  refine ⟨P, hP0, (Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg _ X _ _ P P hX).1 hP ?_, hPe⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL)
/-- 估计 (MvPolynomial.map f p).totalDegree 的上界。 -/ theorem mvPolyLeTotalDegree {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_708 [Fintype μ] {ι : Type} (A : ι → μ → ℤ) {M X b : ℕ} (hb : 1 ≤ b) (hA : ∀ i m, |A i m| ≤ M)
    (hM : card μ * M ≤ X ^ b) (i : ι) : MatDer X b (mvPolyAux_55 A i) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    rw [C_mul_X_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simpa using hb)
  · refine le_trans (Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffBound _ _) (le_trans ?_ hM)
    calc ∑ m, supportCoeff (C (A i m) * MvPolynomial.X m : MvPolynomial μ ℤ) = ∑ m, (A i m).natAbs := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [C_mul_X_eq_monomial, Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeffLeNatAbs]
      _ ≤ ∑ _m : μ, M := Finset.sum_le_sum fun m _ => by
          have := hA i m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
      _ = card μ * M := by simp
/-- 证明所给表示的规模界。 -/ theorem sizedDim_3 (hS : CharZeroIsTranscendenceBasis) {a X L s : ℕ} [Fintype μ] {ι : Type} (T : Fin s → K) (y : μ → K)
    (A : ι → μ → ℤ) (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X)
    (hμ : card μ ≤ a) (hy : ∀ m, Sized X L T (y m)) (hA : ∀ i m, |A i m| ≤ M) (hM : card μ * M ≤ X ^ size L)
    (i : ι) : Sized X (L + dimA a 1) T (natDeg A y i) := by
  have coeffFinsupp_4 : card μ ≤ 2 ^ a := hμ.trans Nat.lt_two_pow_self.le
  have hL : 1 ≤ size L := Nat.one_le_two_pow
  rw [← aevalEq_813]
  exact (hS a X L s K μ T y hT hs hALeL hX coeffFinsupp_4 hy).1 _ (mvPolyAux_708 A hL hA hM i)
/-- 选取 j 等，使所列约束同时成立。 -/ theorem pNeTotalDegree_4 (hS : CharZeroIsTranscendenceBasis) {a X L s : ℕ} [Fintype μ] (T : Fin s → K) (y : μ → K)
    (M : ℕ) (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (hμ : card μ ≤ a)
    (hy : ∀ m, Sized X L T (y m)) (hM : card μ * M ≤ X ^ size L) (ι : Type) [Fintype ι] (A : ι → μ → ℤ)
    (hι : card ι ≤ card μ) (hA : ∀ i m, |A i m| ≤ M) (hDepPos_3 : ¬ AlgebraicIndependent ℚ (natDeg A y)) :
    ∃ (j : ι) (P : MvPolynomial (Option {i // i ≠ j}) ℚ), P ≠ 0 ∧ P.totalDegree ≤ size (L + dimA a 1 + dimA a 1) ∧
      aeval (fun o : Option {i // i ≠ j} => o.elim (natDeg A y j) fun i => natDeg A y i) P = 0 := by
  classical
  obtain ⟨j, S, hjSImpl, hind, halg⟩ := jNotMemAlgIndependent (natDeg A y) hDepPos_3
  have hw : ∀ i, Sized X (L + dimA a 1) T (natDeg A y i) := sizedDim_3 hS T y A M hT hs hALeL hX hμ hy hA hM
  have hS2 : card S ≤ 2 ^ a := by
    calc card S ≤ card ι := Fintype.card_subtype_le _
      _ ≤ a := hι.trans hμ
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  obtain ⟨P, hP0, hPs, hPe⟩ := (hS a X (L + dimA a 1) s K S T (fun i : S => natDeg A y i) hT hs
    (hALeL.trans (Nat.le_add_right _ _)) hX hS2 fun i => hw i).2 (natDeg A y j) (hw j) hind halg
  let g : S → {i // i ≠ j} := fun i => ⟨i, fun h => hjSImpl (h ▸ i.2)⟩
  have hg : Function.Injective g := fun i i' h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨j, rename (Option.map g) (MvPolynomial.map (algebraMap ℤ ℚ) P), ?_, ?_, ?_⟩
  · intro h
    apply hP0
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 :=
      rename_injective _ (Option.map_injective hg) (by rw [h, map_zero])
    exact map_injective _ (RingHom.injective_int _) (by rw [h1, map_zero])
  · exact (totalDegree_rename_le _ _).trans ((mvPolyLeTotalDegree _ _).trans hPs.1)
  · rw [aeval_rename, aeval_map_algebraMap]
    have hcomp : ((fun o : Option {i // i ≠ j} => o.elim (natDeg A y j) fun i => natDeg A y i) ∘ Option.map g) =
        fun o : Option S => o.elim (natDeg A y j) fun i => natDeg A y i := by
      funext o
      cases o <;> rfl
    rw [hcomp]
    exact hPe
omit [CharZero K] in
/-- 证明含多项式取值的等式。 -/ theorem optionEquivLeftEqAeval_4 {R : Type} [CommRing R] [Algebra R K] {r : ℕ} (b : K) (z : Fin r → K)
    (V : MvPolynomial (Option (Fin r)) R) :
    (optionEquivLeft R (Fin r) V).eval₂ (aeval z).toRingHom b = aeval (fun o : Option (Fin r) => o.elim b z) V := by
  have key : (Polynomial.eval₂RingHom (aeval z).toRingHom b).comp
      (optionEquivLeft R (Fin r)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin r) => o.elim b z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin r)) R →+* K => g V) key
/-- 证明含多元多项式的等式。 -/ theorem optionEquivLeftEq_4 {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : MvPolynomial (Option σ) R) :
    (optionEquivLeft R σ V).map (MvPolynomial.map f) = optionEquivLeft S σ (MvPolynomial.map f V) := by
  have key : (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R σ).toRingEquiv.toRingHom =
      (optionEquivLeft S σ).toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => g V) key
/-- 证明含和的等式。 -/ theorem finsuppEqSum_19 {σ : Type} (d : σ →₀ ℕ) (k : ℕ) :
    ((d.optionElim k).sum fun _ e => e) = k + d.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]
/-- 证明所列各项次数条件。 -/ theorem optionEquivLeftBound {σ : Type} {X e : ℕ} (V : MvPolynomial (Option σ) ℤ) (hV : MatDer X e V) :
    (optionEquivLeft ℤ σ V).natDegree ≤ e ∧ ∀ k, MatDer X e ((optionEquivLeft ℤ σ V).coeff k) := by
  classical
  have hcoeff : ∀ k d, ((optionEquivLeft ℤ σ V).coeff k).coeff d = V.coeff (d.optionElim k) :=
    fun k d => optionEquivLeft_coeff_coeff ℤ V k d
  have hdegAux : ∀ (k : ℕ) (d : σ →₀ ℕ), V.coeff (d.optionElim k) ≠ 0 → k + (d.sum fun _ e => e) ≤ e := fun k d h =>
    (finsuppEqSum_19 d k).symm.le.trans ((le_totalDegree (mem_support_iff.mpr h)).trans hV.1)
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra hNeA
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hNeA
    have := hdegAux k d (by rw [← hcoeff]; exact hd)
    omega
  · refine Finset.sup_le fun d hd => ?_
    have := hdegAux k d (by rw [← hcoeff]; exact mem_support_iff.mp hd)
    omega
  · refine le_trans ?_ hV.2
    unfold supportCoeff
    have himage : ∑ d ∈ ((optionEquivLeft ℤ σ V).coeff k).support, (((optionEquivLeft ℤ σ V).coeff k).coeff d).natAbs =
        ∑ c ∈ ((optionEquivLeft ℤ σ V).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (V.coeff c).natAbs := by
      rw [Finset.sum_image fun d₁ _ d₂ _ h => by simpa using congrArg Finsupp.some h]
      exact Finset.sum_congr rfl fun d _ => by rw [hcoeff]
    rw [himage]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hd
/-- 选取 W 使 W ∣ P。 -/ theorem optionEquivLeftEqZero_3 {r : ℕ} (z : Fin r → K) (b : K) (hz : AlgebraicIndependent ℚ z)
    (hb : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim b z) P = 0) :
    ∃ W : MvPolynomial (Option (Fin r)) ℚ, W ∣ P ∧ (optionEquivLeft ℚ (Fin r) W).Monic ∧
      aeval (fun o : Option (Fin r) => o.elim b z) W = 0 := by
  let : Algebra (MvPolynomial (Fin r) ℚ) K := (aeval z).toRingHom.toAlgebra
  have halg : algebraMap (MvPolynomial (Fin r) ℚ) K = (aeval z).toRingHom := rfl
  have : FaithfulSMul (MvPolynomial (Fin r) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).mpr (by rw [halg]; exact hz)
  have hmem : ∀ f : MvPolynomial (Fin r) ℚ, aeval z f ∈ Algebra.adjoin ℚ (Set.range z) := fun f => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  let g : MvPolynomial (Fin r) ℚ →+* Algebra.adjoin ℚ (Set.range z) := (aeval z).toRingHom.codRestrict _ hmem
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, rfl⟩
  have hcomp : (algebraMap (Algebra.adjoin ℚ (Set.range z)) K).comp g = algebraMap (MvPolynomial (Fin r) ℚ) K :=
    RingHom.ext fun _ => rfl
  have hint : IsIntegral (MvPolynomial (Fin r) ℚ) b := by
    obtain ⟨p, hpmAux, hp⟩ := hb
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective g hg p) hpmAux
    refine ⟨q, hqm, ?_⟩
    rw [← hcomp, ← Polynomial.eval₂_map, hq, hp]
  have oneLeExpExp : Polynomial.aeval b (optionEquivLeft ℚ (Fin r) P) = 0 := by
    rw [Polynomial.aeval_def, halg, optionEquivLeftEqAeval_4, hP]
  refine ⟨(optionEquivLeft ℚ (Fin r)).symm (minpoly (MvPolynomial (Fin r) ℚ) b), ?_, ?_, ?_⟩
  · have := map_dvd (optionEquivLeft ℚ (Fin r)).symm (minpoly.isIntegrallyClosed_dvd hint oneLeExpExp)
    simpa using this
  · simpa using minpoly.monic hint
  · rw [← optionEquivLeftEqAeval_4, AlgEquiv.apply_symm_apply, ← halg, ← Polynomial.aeval_def, minpoly.aeval]
end DualCondLiftCondCond_2
open DualCondLiftCondCond_2 NumIntCastDenIntCastTheory in
/-- 证明条件 DualCondLiftCondCond_2。 -/ theorem dimSize : DualCondLiftCondCond_2 := by
  intro optionEquivLeftAux_8 hFH hS a X L s K μ _ _ _ T y b hT hs hALeL hX hμ hy hb hint
  classical
  set L₀ := L + dimA a 2 with hnGe
  set D := size (L₀ + dimA a 1 + dimA a 1) with hD
  have hLeTransEq_146 : a ≤ L₀ := le_trans hALeL (Nat.le_add_right _ _)
  have hy₀ : ∀ m, Sized X L₀ T (y m) := fun m => sizedAux hX (Nat.le_add_right _ _) (hy m)
  have hM : card μ * (D + 1) ^ card μ ≤ X ^ size L₀ := sizeBound_19 hX hμ
  obtain ⟨r, A, hr, hA, hind, hIsIntegralEq_2⟩ := mvPNeEval3 y D (fun ι _ A hι hA hDepPos_3 =>
    pNeTotalDegree_4 hS T y ((D + 1) ^ card μ) hT hs hLeTransEq_146 hX hμ hy₀ hM ι A hι hA hDepPos_3)
  set z := natDeg A y with hz
  have hbz : IsIntegral (Algebra.adjoin ℚ (Set.range z)) b :=
    Arithmetic.V.EffectiveForm.CardAbs.MonotoneFamCond.isIntegralAux_5 (fun x hx => isIntegralAdjoin_19 hIsIntegralEq_2 hx) hint
  have hzs : ∀ i, Sized X (L₀ + dimA a 1) T (z i) := fun i => sizedDim_3 hS T y A _ hT hs hLeTransEq_146 hX hμ hy₀ hA hM i
  have hDotProductEq : card (Fin r) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (hr.trans hμ).trans (Nat.lt_two_pow_self).le
  obtain ⟨MatrixRootCond, hSqNorm, hDimLeAddRight, hPz⟩ := (hS a X (L₀ + dimA a 1) s K (Fin r) T z hT hs (hLeTransEq_146.trans (Nat.le_add_right _ _))
    hX hDotProductEq hzs).2 b (sizedAux hX (by omega) hb) hind hbz.isAlgebraic
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  set MvPolyCarrier_3 := MvPolynomial.map (Int.castRingHom ℚ) MatrixRootCond with mvPolyCastRingHom_7
  have hInjectiveEq_53 : ∀ (σ : Type), Function.Injective (MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)) :=
    fun σ => MvPolynomial.map_injective (σ := σ) (Int.castRingHom ℚ) Int.cast_injective
  have hMapZeroDistinct_10 : MvPolyCarrier_3 ≠ 0 := fun h => hSqNorm (hInjectiveEq_53 _ (by rw [← mvPolyCastRingHom_7, h, map_zero]))
  have realAux_31 : aeval (fun o : Option (Fin r) => o.elim b z) MvPolyCarrier_3 = 0 := by
    rw [mvPolyCastRingHom_7, hcast, MvPolynomial.aeval_map_algebraMap, hPz]
  obtain ⟨W, hWP, maximalIdealVal_2, hW⟩ := optionEquivLeftEqZero_3 z b hind hbz MvPolyCarrier_3 realAux_31
  have hW1Impl : ∃ α, W.coeff α = 1 := by
    refine ⟨(0 : Fin r →₀ ℕ).optionElim (optionEquivLeft ℚ (Fin r) W).natDegree, ?_⟩
    rw [← optionEquivLeft_coeff_coeff, maximalIdealVal_2.coeff_natDegree]
    simp
  have hTotalDegreeEqSupMono : MvPolyCarrier_3.totalDegree ≤ D := (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hDimLeAddRight.1
  have hNatDegreeEq : W.totalDegree ≤ D := by
    obtain ⟨V, hV⟩ := hWP
    have hPolyGtMap : W ≠ 0 := by rintro rfl; exact hMapZeroDistinct_10 (by rw [hV, zero_mul])
    have hV0 : V ≠ 0 := by rintro rfl; exact hMapZeroDistinct_10 (by rw [hV, mul_zero])
    have := MvPolynomial.totalDegree_mul_of_isDomain hPolyGtMap hV0
    rw [← hV] at this
    omega
  have hLogEqLogLeLog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hAbcStatementEqBy_6 : ∀ α, AbcStatement.ht (MvPolyCarrier_3.coeff α) ≤ D * Real.log X := by
    intro α
    rw [mvPolyCastRingHom_7, MvPolynomial.coeff_map, eq_intCast]
    have hle : (MatrixRootCond.coeff α).natAbs ≤ X ^ D := by
      refine le_trans ?_ hDimLeAddRight.2
      by_cases hα : α ∈ MatrixRootCond.support
      · exact Finset.single_le_sum (f := fun β => (MatrixRootCond.coeff β).natAbs) (fun _ _ => Nat.zero_le _) hα
      · simp [MvPolynomial.notMem_support_iff.mp hα]
    refine (abcStatementLeLog _ _ (Nat.one_le_pow _ _ (by omega)) hle).trans (le_of_eq ?_)
    rw [Nat.cast_pow, Real.log_pow]
  have hcard : card (Option (Fin r)) ≤ 2 * a + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have hLogEq_70 := hFH a D ℚ (Option (Fin r)) MvPolyCarrier_3 W (D * Real.log X) hcard hMapZeroDistinct_10 hTotalDegreeEqSupMono hAbcStatementEqBy_6 hWP hW1Impl
  generalize hG : (SubIffFam.arithmeticAux a)^[81] = G at hLogEq_70
  have hBaseMembership : ∀ b, G b ≤ (a + b + 2) ^ (a + 11) ^ (2 * 81) := by
    intro b
    rw [← hG]
    exact (optionEquivLeftAux_8 a).2.1 81 b
  have hH0 : 0 ≤ (G D : ℝ) * (1 + D * Real.log X) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := mul_nonneg (Nat.cast_nonneg D) hLogEqLogLeLog; linarith)
  obtain ⟨N, leSuccExacts, hN, hCommuteEq, hOptionEquivLeft_6, hOptionEquivLeft_9⟩ := mvPolyEqTotalDegree_2 W (a + 1) D _ hH0
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) hNatDegreeEq hLogEq_70
  set e := ((D + 1) ^ (a + 1) + 1) * (G D + 1) * (D + 2) with he
  have hl1Aux : supportCoeff leSuccExacts ≤ X ^ e := by
    have h1 := expLePow_10 hX ((D + 1) ^ (a + 1)) (G D) D _ le_rfl
    have h2 : (supportCoeff leSuccExacts : ℝ) ≤ (X : ℝ) ^ e := by
      refine hOptionEquivLeft_9.trans (le_of_eq_of_le ?_ h1)
      push_cast
      ring_nf
    exact_mod_cast h2
  have hfin := expBd8 G hALeL hBaseMembership
  have hOptionEquivLeft_3 : MatDer X e leSuccExacts := ⟨hOptionEquivLeft_6.trans hfin.1, hl1Aux⟩
  set Q := optionEquivLeft ℤ (Fin r) leSuccExacts with hQEqAdd
  set ψ := (aeval (mvPolyAux_55 A) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial μ ℤ).toRingHom with hψ
  have hQ : Q.map (MvPolynomial.map (Int.castRingHom ℚ)) =
      Polynomial.C (C (N : ℚ)) * optionEquivLeft ℚ (Fin r) W := by
    rw [hQEqAdd, optionEquivLeftEq_4, hCommuteEq, map_mul, optionEquivLeft_C]
  have hLeadingCoeffEq_8 : Q.leadingCoeff = C (N : ℤ) := by
    apply hInjectiveEq_53 (Fin r)
    rw [← Polynomial.leadingCoeff_map_of_injective (hInjectiveEq_53 (Fin r)), hQ, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, maximalIdealVal_2.leadingCoeff, mul_one, MvPolynomial.map_C]
    simp
  have hOptionEquivLeft : ψ (C (N : ℤ)) = C (N : ℤ) := by
    rw [hψ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, MvPolynomial.algebraMap_eq]
  have hCNImpl : (C (N : ℤ) : MvPolynomial μ ℤ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact_mod_cast hN.ne'
  have hB : e ≤ size (L + dimA a 3) := le_trans (Nat.le_add_right _ _) hfin.2
  obtain ⟨hDegreeEqWithBot, hQc⟩ := optionEquivLeftBound leSuccExacts hOptionEquivLeft_3
  refine ⟨Q.map ψ, N, hN, ?_, ⟨(Polynomial.natDegree_map_le).trans (hDegreeEqWithBot.trans hB), fun k => ?_⟩, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [hLeadingCoeffEq_8, hOptionEquivLeft]; exact hCNImpl), hLeadingCoeffEq_8, hOptionEquivLeft]
  · rw [Polynomial.coeff_map]
    have hsub := (Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg (Fin r) X e (size L₀) (Q.coeff k) (Q.coeff k) hX).2.2.2.2.2 μ (mvPolyAux_55 A) (hQc k)
      (mvPolyAux_708 A Nat.one_le_two_pow hA hM)
    exact (Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg μ X _ _ _ 0 hX).1 hsub hfin.2
  · have hcomp : (aeval y).toRingHom.comp ψ = (aeval z).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp [hψ]
      · simp [hψ, aevalEq_813, hz]
    rw [Polynomial.eval₂_map, hcomp, optionEquivLeftEqAeval_4, ← MvPolynomial.aeval_map_algebraMap ℚ, ← hcast, hCommuteEq,
      map_mul, hW, mul_zero]
end Arithmetic.V.SharpForm
end
end

/- P.M71453 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
namespace DualCondCond_4
section Norm
variable {σ τ : Type}
/-- 给出 supportCoeff P 的等价表达式。 -/ theorem supportCoeffEqCoeff_2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    supportCoeff P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold supportCoeff
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.mp hm]
/-- 估计 supportCoeff (P + Q) 的上界。 -/ theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (P + Q) (P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_2 P (P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_2 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
/-- 估计 supportCoeff (∑ i ∈ s, f i) 的上界。 -/ theorem supportCoeffBound {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 分类得 supportCoeff (monomial m c) = c.natAbs。 -/ theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeff]
  · simp [supportCoeff, support_monomial, hc]
/-- 估计 supportCoeff (P * Q) 的上界。 -/ theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound _ _).trans ?_
  unfold supportCoeff
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (supportCoeffBound _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [monomial_mul_monomial, supportCoeffLeNatAbs, Int.natAbs_mul]
/-- 估计 supportCoeff (∏ i ∈ s, f i) 的上界。 -/ theorem supportCoeffBound_5 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    supportCoeff (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, ← monomial_zero', supportCoeffLeNatAbs]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 证明 supportCoeff (P ^ n) ≤ supportCoeff P ^ n。 -/ theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (n : ℕ) : supportCoeff (P ^ n) ≤ supportCoeff P ^ n := by
  simpa using supportCoeffBound_5 (Finset.range n) fun _ => P
/-- 证明所列各项多项式取值条件。 -/ theorem aevalLeSupportCoeff_3 {π : Type} (q : π → ℤ) {B d : ℕ} (hB : 1 ≤ B) (hq : ∀ k, (q k).natAbs ≤ B)
    (P : MvPolynomial (π ⊕ τ) ℤ) (hP : P.totalDegree ≤ d) :
    (aeval (Sum.elim (fun k => C (q k)) X) P).totalDegree ≤ d ∧
      supportCoeff (aeval (Sum.elim (fun k => C (q k)) X) P) ≤ supportCoeff P * B ^ d := by
  classical
  set f : π ⊕ τ → MvPolynomial τ ℤ := Sum.elim (fun k => C (q k)) X with hf
  have hfdegImpl : ∀ v, (f v).totalDegree ≤ 1 := by
    rintro (k | t)
    · show (C (q k)).totalDegree ≤ 1
      rw [totalDegree_C]
      exact Nat.zero_le 1
    · show (X t : MvPolynomial τ ℤ).totalDegree ≤ 1
      rw [totalDegree_X]
  have hSummableEqBy_2 : ∀ v, supportCoeff (f v) ≤ B := by
    rintro (k | t)
    · show supportCoeff (C (q k)) ≤ B
      rw [← monomial_zero', supportCoeffLeNatAbs]
      exact hq k
    · show supportCoeff (X t : MvPolynomial τ ℤ) ≤ B
      rw [X, supportCoeffLeNatAbs]
      exact hB
  have htermA : ∀ m ∈ P.support, (aeval f (monomial m (P.coeff m))).totalDegree ≤ d ∧
      supportCoeff (aeval f (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs * B ^ d := by
    intro m hm
    have hdegAux : ∑ v ∈ m.support, m v ≤ d := (le_totalDegree hm).trans hP
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans hdegAux)
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m v) (hfdegImpl v)
    · refine (supportCoeffBound_2 _ _).trans ?_
      rw [← monomial_zero', supportCoeffLeNatAbs]
      refine Nat.mul_le_mul_left _ ?_
      refine (supportCoeffBound_5 _ _).trans ?_
      calc ∏ v ∈ m.support, supportCoeff (f v ^ m v) ≤ ∏ v ∈ m.support, B ^ m v :=
            Finset.prod_le_prod fun v _ => (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hSummableEqBy_2 v) _)
        _ = B ^ ∑ v ∈ m.support, m v := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B ^ d := Nat.pow_le_pow_right hB hdegAux
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (htermA m hm).1)
  · refine (supportCoeffBound _ _).trans ?_
    rw [supportCoeff, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (htermA m hm).2
end Norm
section FilterH
variable {κ ι : Type} (φ : κ → MvPolynomial ι ℤ)
/-- 取值为 Σ o : κ, (φ o).support。 -/ abbrev supportAux_2 := Σ o : κ, (φ o).support
/-- 用有限和定义 specIdentity。 -/ def specIdentity (o : κ) : MvPolynomial (supportAux_2 φ ⊕ ι) ℤ :=
  ∑ m ∈ (φ o).support.attach, X (Sum.inl ⟨o, m⟩) * rename Sum.inr (monomial (m : ι →₀ ℕ) 1)
/-- 取值为 (φ k.1).coeff k.2。 -/ def mat74 (k : supportAux_2 φ) : ℤ := (φ k.1).coeff k.2
/-- 化简左端为 map (Int.castRingHom ℚ) (φ o)。 -/ theorem matrixEqCastRingHom (o : κ) :
    subst (fun k => (mat74 φ k : ℚ)) (specIdentity φ o) = map (Int.castRingHom ℚ) (φ o) := by
  conv_rhs => rw [as_sum (φ o), map_sum, ← Finset.sum_attach (φ o).support]
  rw [specIdentity, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : ι →₀ ℕ))]
  simp [mat74, Finsupp.prod]
/-- 证明含支撑的等式。 -/ theorem inlEqMonomial (k : supportAux_2 φ) (m : ι →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (supportAux_2 φ ⊕ ι) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]
/-- 以 t.card 作为系数大小的上界。 -/ theorem supportCoeffLeCard_6 {α σ : Type} (t : Finset α) (e : α → σ →₀ ℕ) :
    supportCoeff (∑ j ∈ t, monomial (e j) (1 : ℤ)) ≤ t.card := by
  refine (supportCoeffBound _ _).trans ?_
  simp [supportCoeffLeNatAbs]
/-- 估计 P.support.card 的上界。 -/ theorem supportLeTotalDegree [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases hvAux : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) hvAux
      · simp [Finsupp.notMem_support_iff.mp hvAux]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp
/-- 证明所列各项总次数条件。 -/ theorem specEqLeSupportCoeff (o : κ) {D : ℕ} (hD : (φ o).totalDegree ≤ D) :
    (specIdentity φ o).totalDegree ≤ D + 1 ∧ supportCoeff (specIdentity φ o) ≤ (φ o).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : specIdentity φ o = ∑ m ∈ (φ o).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨o, m⟩) 1 + (m : ι →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => inlEqMonomial φ _ _
    rw [h]
    exact (supportCoeffLeCard_6 _ _).trans (Finset.card_attach).le
/-- 证明总次数与系数绝对值之和的界。 -/ theorem specEqBound [Fintype ι] (a D : ℕ) (hι : Fintype.card ι ≤ 2 ^ (a + 2)) (o : κ)
    (hD : (φ o).totalDegree ≤ D) : BddDegA ((D + 1) * 2 ^ (a + 2)) (specIdentity φ o) := by
  obtain ⟨h1, h2⟩ := specEqLeSupportCoeff φ o hD
  have hpos : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hpos), ?_⟩
  change supportCoeff (specIdentity φ o) ≤ _
  calc supportCoeff (specIdentity φ o) ≤ (D + 1) ^ Fintype.card ι := h2.trans (supportLeTotalDegree _ hD)
    _ ≤ (D + 1) ^ 2 ^ (a + 2) := Nat.pow_le_pow_right (Nat.succ_pos D) hι
    _ ≤ (2 ^ (D + 1)) ^ 2 ^ (a + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((D + 1) * 2 ^ (a + 2)) := (pow_mul _ _ _).symm
/-- 给出 map 的计算公式。 -/ theorem mvP7 {π τ : Type} (q : π → ℤ) (P : MvPolynomial (π ⊕ τ) ℤ) :
    map (Int.castRingHom ℚ) (aeval (Sum.elim (fun k => C (q k)) X) P) = subst (fun k => (q k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, subst, subst, subst, map_add]
  | mul_X P n hP =>
    rw [map_mul, map_mul, hP]
    simp only [subst, map_mul, aeval_X]
    cases n <;> simp
end FilterH
section Growth
/-- 证明 n ≤ 2 ^ 2 ^ n。 -/ theorem yLeTower (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)
/-- 证明 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q。 -/ theorem monotoneTower {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
/-- 证明 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p。 -/ theorem towerEq_2 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]
/-- 证明 x + y ≤ 2 ^ 2 ^ (p + 1)。 -/ theorem towerEq {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [towerEq_2]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith
/-- 证明 x * y ≤ 2 ^ 2 ^ (p + 1)。 -/ theorem mulLePow_14 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [towerEq_2]
  exact Nat.mul_le_mul hx hy
/-- 证明 x ^ e ≤ 2 ^ 2 ^ (p + q)。 -/ theorem powBoundAux_198 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]
/-- 以 size (L + 900 * (a + 1)) 作为左端的上界。 -/ theorem rankLePow (hcastAux : SubIffFam.MonotoneCondCond) (a L : ℕ) :
    (size L + 1) * (SubIffFam.arithmeticAux (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) ≤ size (L + 900 * (a + 1)) := by
  have hD : size L + 1 ≤ 2 ^ 2 ^ (L + 1) := towerEq le_rfl Nat.one_le_two_pow
  have hD' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 2) := hD.trans (monotoneTower (by omega))
  have hA : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 2) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (monotoneTower (by omega))
  have hg : (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 3) := mulLePow_14 hD' hA
  have ha : 2 ^ (a + 1) ≤ 2 ^ 2 ^ (L + a + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (monotoneTower (by omega))
  have hsum : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 4) := towerEq ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + a + 4) := (yLeTower 2).trans (monotoneTower (by omega))
  have hbase : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) + 2 ≤ 2 ^ 2 ^ (L + a + 5) := towerEq hsum htwo
  have hexpAux : (2 ^ (a + 1) + 11) ^ (2 * 81) ≤ 2 ^ ((a + 5) * 162) := by
    rw [pow_mul (2 : ℕ) (a + 5) 162]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h : 2 ^ (a + 5) = 16 * 2 ^ (a + 1) := by rw [show a + 5 = (a + 1) + 4 by omega, pow_add]; ring
    omega
  have hitAux := ((hcastAux _).2.1 81 ((size L + 1) * 2 ^ (a + 2))).trans (powBoundAux_198 hbase hexpAux)
  have hD'' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 5 + (a + 5) * 162) := hD.trans (monotoneTower (by omega))
  exact (mulLePow_14 hD'' hitAux).trans (monotoneTower (by omega))
end Growth
end DualCondCond_4
open DualCondCond_4 in
/-- 证明条件 DualCondCond_4。 -/ theorem hcastMvPoly : DualCondCond_4 := by
  classical
  intro hcastAux numAux_6 a X L K ι _ _ _ T ρ h x hι hALeL hX hρ hh hEt
  have hcast : ∀ {σ : Type} (P : MvPolynomial σ ℤ) (y : σ → K), aeval y (map (Int.castRingHom ℚ) P) = aeval y P := by
    intro σ P y
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  let φ : Option ι → MvPolynomial ι ℤ := fun o => o.elim h ρ
  have hdegAux : ∀ o, (φ o).totalDegree ≤ size L := by
    rintro (_ | i)
    · exact hh.1
    · exact (hρ i).1
  have hnorm : ∀ o, supportCoeff (φ o) ≤ X ^ size L := by
    rintro (_ | i)
    · exact hh.2
    · exact (hρ i).2
  have hb := fun o => specEqBound φ a (size L) hι o (hdegAux o)
  have hUniv : AevalPderivCond T (fun i => subst (fun k => (mat74 φ k : ℚ)) (specIdentity φ (some i))) x := by
    simp only [matrixEqCastRingHom]
    refine ⟨fun i hi => ?_, fun v hvAux hrel => hEt.2 v hvAux fun i hi => ?_⟩
    · rw [hcast]
      exact hEt.1 i hi
    · have := hrel i hi
      simpa [φ, pderiv_map, hcast] using this
  have hcard : Fintype.card ι ≤ 2 * 2 ^ (a + 1) := by
    rw [← pow_succ']
    exact hι
  obtain ⟨P, hPb, hP0, hPz⟩ := numAux_6 (2 ^ (a + 1)) ((size L + 1) * 2 ^ (a + 2)) ℚ K (supportAux_2 φ) ι
    (fun k => (mat74 φ k : ℚ)) T (fun i => specIdentity φ (some i)) (specIdentity φ none) x hcard (fun i => hb (some i))
    (hb none) hUniv
  set N := (SubIffFam.arithmeticAux (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) with hN
  have hmapAux := mvP7 (mat74 φ) P
  have hB : ∀ k, (mat74 φ k).natAbs ≤ X ^ size L := fun k =>
    (Finset.single_le_sum (f := fun m => ((φ k.1).coeff m).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
      (hnorm k.1)
  have hX1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hNatDegreeLeN_2, hNatDegreeEqLeAntisymm⟩ := aevalLeSupportCoeff_3 (mat74 φ) hX1 hB P hPb.1
  have hBornologyLeLog := rankLePow hcastAux a L
  rw [← hN] at hBornologyLeLog
  refine ⟨aeval (Sum.elim (fun k => C (mat74 φ k)) MvPolynomial.X) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro hAevalGtElim
    apply hP0
    rw [← hmapAux, hAevalGtElim, map_zero]
  · exact hNatDegreeLeN_2.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hBornologyLeLog)
  · calc _ ≤ supportCoeff P * (X ^ size L) ^ N := hNatDegreeEqLeAntisymm
      _ ≤ 2 ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ hPb.2
      _ ≤ X ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
      _ = X ^ ((size L + 1) * N) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ X ^ size (L + 900 * (a + 1)) := Nat.pow_le_pow_right (by omega) hBornologyLeLog
  · have hh' : aeval x (subst (fun k => (mat74 φ k : ℚ)) (specIdentity φ none)) = aeval x h := by
      rw [matrixEqCastRingHom]
      exact hcast _ _
    rw [hh', ← hmapAux, hcast] at hPz
    exact hPz
end Arithmetic.V.SharpForm
end
end

/- P.M67242 -/
section
noncomputable section
namespace Arithmetic.One
open NumberField Arithmetic.V Arithmetic.V.SubIffFam Real
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Arithmetic.V.RationalAbc.ModularFormHeights (surjIffVal haveIPrime)
/-- 给出 log (surjIffVal (some q) x) 的等价表达式。 -/ theorem logEqVAdd (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) : log (surjIffVal (some q) x) = -(padicValRat q x * log (q : ℕ)) := by
  rw [haveIPrime.1, elimPadicNorm, Option.elim, padicNorm.eq_zpow_of_ne_zero hx]
  push_cast
  rw [log_zpow, Int.cast_neg, neg_mul]
/-- 证明 log (q : ℕ) 为正。 -/ theorem logPos_20 (q : Nat.Primes) : 0 < log (q : ℕ) := log_pos (Nat.one_lt_cast.2 q.2.one_lt)
/-- 证明 padicValRat q x 非负。 -/ theorem padicNonneg (q : Nat.Primes) {x : ℚ} (h : surjIffVal (some q) x ≤ 1) : 0 ≤ padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have := log_nonpos ((surjIffVal _).nonneg x) h
    rw [logEqVAdd q hx, neg_nonpos] at this
    exact_mod_cast nonneg_of_mul_nonneg_left this (logPos_20 q)
/-- 证明 surjIffVal (some q) n ≤ 1。 -/ theorem oneBound_27 (q : Nat.Primes) (n : ℤ) : surjIffVal (some q) n ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [haveIPrime.1, elimPadicNorm, Option.elim]
  exact_mod_cast padicNorm.of_int n
/-- 证明 surjIffVal (some q) n ≤ 1。 -/ theorem oneBound_134 (q : Nat.Primes) (n : ℕ) : surjIffVal (some q) n ≤ 1 := by exact_mod_cast oneBound_27 q n
/-- 证明 surjIffVal none n = n。 -/ theorem nEq_28 (n : ℕ) : surjIffVal none n = n := by simp [haveIPrime.1, elimPadicNorm]
/-- 选取 e 使 e.natAbs ≤ W。 -/ theorem fEqMonom (w : AbsoluteValue ℚ ℝ) {u x : ℚ} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0) (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀, map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity), log_one] <;>
    push_cast <;> linarith
section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r} (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
/-- 选取满足所列约束的 κ。 -/ theorem exetaleChart (isInt181 : 𝓛.RelativeAt x V A) (w : AbsoluteValue ℚ ℝ) (infPlace : EtaleCoord σ s 𝓛.s r) (u : Bool × Bool → ℚˣ) (D l' : ℕ)
    {W : ℕ} (ptFil : infPlace.ShiftCond W) (hu : ∀ b, w (u (b, infPlace.real)) ≤ 1) (hw : if infPlace.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infPlace.kind = 1 → w (infPlace.e infPlace.i₀) = 1 ∧ ∀ l, w (infPlace.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, infPlace.real) : ℚ) ^ (-infPlace.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, infPlace.real) : ℚ) ^ (infPlace.e l + if infPlace.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id infPlace.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (infPlace.B j) = 0) →
      ∀ l, w (u (true, infPlace.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ ℚ, C.det ≠ 0 → (∀ a, ∃ ρ : ℚ, w (u (false, infPlace.real) * ρ) ≤ 1 ∧ (infPlace.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * infPlace.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : EtaleCoord σ s 𝓛.s r, κ.Regular (arithmeticRelativeForm ε x V A ν) W ∧
      (∀ i, w (adjIdeal u κ.real (κ.evalE2 (arithmeticRelativeForm ε x V A ν) i)) ≤ 1) ∧
      log (w (adjIdeal u κ.real (κ.mvP4 (arithmeticRelativeForm ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, infPlace.real))) +
          (infPlace.valuationEqOne_2 D W - if infPlace.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, infPlace.real))) := by
  have x0 := isInt181.ne_zero
  have hV : ∀ a b, (arithmeticRelativeForm ε x V A ν).x (.inl (ε b)) * (arithmeticRelativeForm ε x V A ν).V (.inl (ε b)) a = if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((isInt181.dual _ _).trans (by simp))
  have base : infPlace.algMap (arithmeticRelativeForm ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (infPlace.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (arithmeticRelativeForm ε x V A ν).ν l a + ∑ k, (arithmeticRelativeForm ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [arithmeticRelativeForm, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := valuationDistinct_5 w infPlace (arithmeticRelativeForm ε x V A ν) ε (u (false, infPlace.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right (x0 _)) l
  refine ⟨{infPlace with τ := τ}, ⟨ptFil, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (EtaleCoord.lastEqOne {infPlace with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, hKind⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (hKind l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, arithmeticRelativeForm, mul_div_assoc]
  have idealMem : (EtaleCoord.radial {infPlace with τ := τ} (s + r) : ℝ) * l' = if infPlace.kind = 1 then (l' : ℝ) else 0 := by
    simp [EtaleCoord.radial]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, infPlace.real)).ne_zero
  have a₆ := w.pos (u (true, infPlace.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV ptFil hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (infPlace.valuationEqOne_2 D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← idealMem, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [EtaleCoord.mvP4]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) l')
/-- 证明集合的有限性。 -/ theorem etaleCoordinatesShiftCond (s' W : ℕ) : {κ : EtaleCoord σ s s' r | κ.ShiftCond W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩, ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end
/-- 证明集合的有限性。 -/ theorem supportGtLog_4 (y : ℚ) : (Function.support fun w => log (surjIffVal w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · simpa only [haveIPrime.1] using (haveIPrime.2.2 y h).1
/-- 选取 U 使 U ≠ 0。 -/ theorem uNeLog (T : Finset Nat.Primes) (k : Nat.Primes → ℕ) (hk : ∀ q ∉ T, k q = 0) : ∃ U : ℕ, U ≠ 0 ∧
    log U = ∑ q ∈ T, k q * log (q : ℕ) ∧ ∀ q, -log (surjIffVal (some q) U) = k q * log (q : ℕ) := by
  classical
  refine ⟨∏ q ∈ T, (q : ℕ) ^ k q, Finset.prod_ne_zero_iff.2 fun q _ => pow_ne_zero _ q.2.ne_zero, ?_, fun q => ?_⟩
  · push_cast
    rw [log_prod fun q _ => pow_ne_zero _ (Nat.cast_ne_zero.2 q.2.ne_zero)]
    simp only [log_pow]
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have ne : ∀ q' : Nat.Primes, ((q' : ℕ) : ℚ) ≠ 0 := fun q' => Nat.cast_ne_zero.2 q'.2.ne_zero
    push_cast
    rw [map_prod, log_prod fun q' _ => ((surjIffVal _).pos (pow_ne_zero _ (ne q'))).ne']
    simp only [map_pow, log_pow, logEqVAdd q (ne _), padicValRat.of_nat]
    rw [Finset.sum_eq_single q (fun q' _ h => ?_) fun h => by simp [hk q h]]
    · simp
    · have : Fact (q' : ℕ).Prime := ⟨q'.2⟩
      simp [padicValNat_primes fun e => h (Subtype.ext e).symm]
/-- 证明条件 ArithRelativeFormCond_5。 -/ theorem valuationEqArch : ArithRelativeFormCond_5 := by
  classical
  rintro - - σ _ _ r r' s K k D W l' 𝓛 ε x V A ν J Λ hr hK hk hOneLeLogDiscr hDW hl isInt181 ⟨-, -, m₀, m₁, m0, m1, hΛ, hB⟩ hJA hH
    ⟨S, o, o', sqrtAux_6, hG, ho⟩ z
  choose B hB using hB
  have x0 := isInt181.ne_zero
  have hCardEqBy_13 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr ε, Fintype.card_fin, Fintype.card_fin]
  have submodAux_24 : 0 < W := lt_of_lt_of_le (by positivity) (hl.trans (hOneLeLogDiscr.trans hDW))
  have unifIffSr : (1 : ℝ) ≤ W := Nat.one_le_cast.2 submodAux_24
  obtain ⟨n, hn⟩ : ∃ n : Option Nat.Primes → ℝ, ∀ w, n w = ∑ l, |log (surjIffVal w (x l))| := ⟨_, fun _ => rfl⟩
  have n0 : ∀ w, 0 ≤ n w := fun w => hn w ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nlA : ∀ w l, |log (surjIffVal w (x l))| ≤ n w := fun w l =>
    hn w ▸ Finset.single_le_sum (f := fun l => |log (surjIffVal w (x l))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have sumEqLog : ∀ T : Finset (Option Nat.Primes), ∑ w ∈ T, n w ≤ 2 * (K * J) := fun T => by
    simp only [hn]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun l _ => ?_).trans ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left hH zero_le_two))
    have := (haveIPrime.2.2 _ (x0 l)).2.2
    simp only [← haveIPrime.1] at this
    rw [finsum_eq_sum_of_support_subset (s := T ∪ (supportGtLog_4 (x l)).toFinset) _ fun w h => by
      simpa using Or.inr (by simpa using h)] at this
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => abs_nonneg _).trans
      (this.trans_eq (by simp [AbcStatement.ht]))
  obtain ⟨N, hN⟩ : ∃ N : Nat.Primes → ℕ, ∀ q, N q = ∑ l, (padicValRat q (x l)).natAbs := ⟨_, fun _ => rfl⟩
  have nN : ∀ q, n (some q) = N q * log (q : ℕ) := fun q => by
    simp only [hn, hN, logEqVAdd q (x0 _), abs_neg, abs_mul, abs_of_pos (logPos_20 q), Nat.cast_sum, Finset.sum_mul,
      Nat.cast_natAbs, Int.cast_abs]
  have fin : {q | N q ≠ 0}.Finite :=
    ((Set.finite_iUnion fun l => supportGtLog_4 (x l)).preimage (Option.some_injective _).injOn).subset fun q h => by
      obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hn _).symm.trans_ne ((nN q).trans_ne
        (mul_ne_zero (Nat.cast_ne_zero.2 h) (logPos_20 q).ne')))
      exact Set.mem_iUnion.2 ⟨l, abs_ne_zero.1 h⟩
  obtain ⟨U, U0A, hU₁, hU⟩ := uNeLog fin.toFinset (fun q => if N q = 0 then 0 else N q / W + 1) fun q h =>
    ite_eq_left (by simpa using h)
  obtain ⟨M, M0, M₁, M₂, M₃⟩ : ∃ M : ℕ, M ≠ 0 ∧ 0 < log M ∧ n none ≤ W * log M ∧ W * log M ≤ n none + 2 * W := by
    have e1 : 1 ≤ exp (n none / W) := one_le_exp (div_nonneg (n0 _) W.cast_nonneg)
    have e2 := Nat.le_ceil (exp (n none / W))
    have e3A := Nat.ceil_lt_add_one (exp_pos (n none / W)).le
    refine ⟨⌈exp (n none / W)⌉₊ + 1, Nat.succ_ne_zero _, log_pos (by push_cast; linarith), ?_, ?_⟩
    · rw [← div_le_iff₀' (by linarith), le_log_iff_exp_le (by positivity)]
      push_cast
      linarith
    · rw [← le_div_iff₀' (by linarith), add_div, mul_div_cancel_right₀ _ (by linarith), log_le_iff_le_exp (by positivity),
        exp_add]
      push_cast
      nlinarith [add_one_le_exp (2 : ℝ)]
  let u : Bool × Bool → ℚˣ := fun b => if b.2 then (Units.mk0 ((if b.1 then m₁ else M : ℕ) : ℚ) (by split_ifs <;> positivity))⁻¹
    else Units.mk0 ((if b.1 then m₀ else U : ℕ) : ℚ) (by split_ifs <;> positivity)
  have u₁ : (u (false, false) : ℚ) = U := rfl
  have lamSm : (u (true, false) : ℚ) = m₀ := rfl
  have u₃ : (u (false, true) : ℚ) = (M : ℚ)⁻¹ := rfl
  have u₄ : (u (true, true) : ℚ) = (m₁ : ℚ)⁻¹ := rfl
  clear_value u
  let τ₀ : Fin (s + r) ≃ σ ⊕ Fin r := finSumFinEquiv.symm.trans (ε.sumCongr (Equiv.refl _))
  have P0 : (primorial W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (primorial_pos W).ne'
  have pole : ∀ e : σ ⊕ Fin r → ℤ, (∀ l, (e l).natAbs ≤ W) → ((W + ∑ l, (e l).natAbs : ℕ) : ℝ) ≤ (K + 1) * W := fun e h => by
    have := (Finset.sum_le_card_nsmul _ _ W fun l _ => h l).trans (Nat.mul_le_mul_right W hCardEqBy_13)
    exact_mod_cast (by linarith : W + ∑ l, (e l).natAbs ≤ (K + 1) * W)
  have end3 : (0 : ℝ) ≤ D - l' := sub_nonneg.2 (Nat.cast_le.2 hOneLeLogDiscr)
  have K0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have key : ∀ w, ∃ κ : EtaleCoord σ s 𝓛.s r, κ.Regular z W ∧ (∀ i, surjIffVal w (adjIdeal u κ.real (κ.evalE2 z i)) ≤ 1) ∧
      log (surjIffVal w (adjIdeal u κ.real (κ.mvP4 z D W l'))) + l' * w.elim o' (fun q => o q * log (q : ℕ)) ≤
        D * log (surjIffVal w (∏ l, x l)) - l' * log (surjIffVal w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (surjIffVal w m₀) - (K + 1) * W * log (surjIffVal w (primorial W)) +
          (D - l' + 2 * K + 2) * n w + w.elim J fun _ => 0 := by
    rintro (_ | q)
    · have inv : ∀ m : ℕ, log (surjIffVal none (m : ℚ)⁻¹) = -log m := fun m => by rw [map_inv₀, nEq_28, log_inv]
      choose e e₁ e₂ using fun l => fEqMonom (surjIffVal none) (inv_ne_zero         (Nat.cast_ne_zero.2 M0)) (x0 l)
        (by rwa [inv, neg_neg]) (by rw [inv, neg_neg]; exact (nlA _ l).trans M₂)
      obtain ⟨κ, κ₁, κ₂, κ₃⟩ := exetaleChart ε isInt181 (surjIffVal none) ⟨2, true, e, .inr ⟨0, hr⟩, τ₀, B none⟩ u D l'
        ⟨e₁, nofun, nofun⟩ (by
          rintro (_ | _) <;> simp only [u₃, u₄, map_inv₀, nEq_28] <;>
            exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (by omega))) (nEq_28 2) nofun (fun l => u₃ ▸ e₂ l)
        ⟨(hB none).1, fun b y h l => by
          have := (hB none).2 b y h l
          rw [← haveIPrime.1, map_mul, nEq_28] at this
          rw [u₄, map_mul, map_inv₀, nEq_28, inv_mul_le_iff₀ (by positivity),  mul_one]
          exact le_of_mul_le_mul_left this (by positivity)⟩ (O := o') fun C C0  h => by
          refine ((ho C C0).2 fun a l => ?_).trans_eq (by rw [haveIPrime.1]; rfl)
          obtain ⟨ρ, -, h₁, h₂⟩ := h a
          have := h₂ l
          rw [h₁ nofun, zero_mul, sub_zero, haveIPrime.1, elimPadicNorm, Option.elim] at this
          exact_mod_cast this
      refine ⟨κ, κ₁, κ₂, κ₃.trans ?_⟩
      have h₁ := mul_le_mul_of_nonneg_right (pole e e₁) M₁.le
      have h₂ : log (primorial W) ≤ W * 2 := (log_le_log (Nat.cast_pos.2 (primorial_pos W))
        (Nat.cast_le.2 (primorial_le_four_pow W))).trans (by
          rw [Nat.cast_pow, log_pow, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
          exact mul_le_mul_of_nonneg_left (by push_cast; linarith [log_two_lt_d9]) W.cast_nonneg)
      have h₃ : ((Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) ≤ K * (W + 1) := by
        exact_mod_cast Nat.mul_le_mul hCardEqBy_13 (Nat.succ_le_succ hDW)
      rw [log_mul (by positivity) (by positivity)] at hΛ
      have analyticAtA : 0 ≤ log m₀ + log m₁ := add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
      have h₄ := mul_le_mul h₃ hΛ analyticAtA (by positivity)
      have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ (K +   1) * W)
      have h₆ := mul_le_mul_of_nonneg_left M₃ (by positivity : (0 : ℝ) ≤ K + 1)
      have hValueNonneg_39 := analyticAtA.trans hΛ
      have h₇ : 0 ≤ (K + 1) * (6 * W ^ 2 + 14 * W + 8) + (W + 1) * (8 * (K + 1) * W + 7 * K + 8) * Λ := by positivity
      have h₈ := mul_nonneg (by linarith : (0 : ℝ) ≤ D - l' + K + 1) (n0 none)
      change _ + (((W + ∑ l, (e l).natAbs : ℕ) : ℝ) - 0) * _ ≤ _ + J
      rw [u₃, u₄, inv, inv, nEq_28, nEq_28]
      push_cast at hJA
      linarith
    · have lq := logPos_20 q
      have hP : log (surjIffVal (some q) (primorial W)) ≤ 0 := log_nonpos ((surjIffVal _).nonneg _) (oneBound_134 q _)
      have hP' := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (K + 1) * W) hP
      have main := fun (kind : Fin 3) e i₀ ptFil hk hx (hq : kind = 1 → -log (surjIffVal (some q) U) = log (q : ℕ) ∧
          e = fun l => padicValRat q (x l)) =>
        exetaleChart ε isInt181 (surjIffVal (some q)) ⟨kind, false, e, i₀, τ₀, B (some q)⟩ u D l' (W := W) ptFil
          (by rintro (_ | _) <;> simp only [u₁, lamSm, oneBound_134]) (haveIPrime.2.1 q) hk hx
          ⟨(hB _).1, fun b y h l => by rw [lamSm, haveIPrime.1]; exact (hB _).2 b y h l⟩ (O := o q * log (q : ℕ)) fun C C0 h => by
            rw [logEqVAdd q C0, neg_neg]
            refine mul_le_mul_of_nonneg_right ((ho C C0).1 q fun a => ?_) lq.le
            obtain ⟨ρ, h₀, h₁, h₂⟩ := h a
            by_cases hk : kind = 1
            · obtain ⟨h₃, rfl⟩ := hq hk
              refine ⟨ρ, padicNonneg q (le_of_eq_of_le ?_ h₀), fun l => padicNonneg q (h₂ l)⟩
              have q0 : ((q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.2.ne_zero
              have e : surjIffVal (some q) (q : ℕ) = surjIffVal (some q) U := by
                apply log_injOn_pos ((surjIffVal (some q)).pos q0) ((surjIffVal (some q)).pos (Nat.cast_ne_zero.2 U0A))
                rw [logEqVAdd q q0, padicValRat.self q.2.one_lt, Int.cast_one, one_mul, neg_eq_iff_eq_neg, h₃]
              rw [map_mul, map_mul, u₁, e]
            · exact ⟨0, by simp, fun l => padicNonneg q (by simpa [h₁ hk] using h₂ l)⟩
      simp only [u₁, lamSm] at main
      clear ho hB hG sqrtAux_6 hH hJA hΛ hl sumEqLog hn hU₁ fin M₁ M₂ M₃ u₃ u₄ hK hk hCardEqBy_13 hOneLeLogDiscr hDW
      have exact : ∀ e : σ ⊕ Fin r → ℤ, (∀ l, log (surjIffVal (some q) (x l)) = e l * log (surjIffVal (some q) U)) → ∀ l,
          surjIffVal (some q) (x l / 1 * (U : ℚ) ^ (-e l)) ≤ 1 ∧ surjIffVal (some q) (1 / x l * (U : ℚ) ^ (e l + 0)) ≤ 1 := fun e h l => by
        have p₁ := (surjIffVal (some q)).pos (x0 l)
        have p₂ := (surjIffVal (some q)).pos (Nat.cast_ne_zero.2 U0A)
        constructor <;> rw [← log_nonpos_iff ((surjIffVal _).nonneg _), map_mul, map_zpow₀, map_div₀, map_one,
          log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity), log_one, h] <;> simp
      have hDifferentiableAtEq := hU q
      have instValSubrMax := nN q
      have h₈ := mul_nonneg end3 (n0 (some q))
      have h₉ := mul_nonneg K0 (n0 (some q))
      by_cases h0 : N q = 0
      · obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 0 0 (.inr ⟨0, hr⟩) ⟨fun _ => submodAux_24.le, fun _ => rfl, nofun⟩ nofun (exact 0 fun l => by
          have := nlA (some q) l
          rw [instValSubrMax, h0] at this
          simpa [-log_eq_zero] using this) nofun
        refine ⟨κ, κ₁, κ₂, κ₃.trans ?_⟩
        change _ + (((0 : ℕ) : ℝ) - 0) * _ ≤ _ + 0
        push_cast
        linarith [n0 (some q)]
      rw [ite_eq_right h0] at hDifferentiableAtEq
      by_cases h1 : N q < W ∧ W < q
      · rw [Nat.div_eq_of_lt h1.1, zero_add, Nat.cast_one, one_mul] at hDifferentiableAtEq
        obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hN q).symm.trans_ne h0)
        have le : ∀ l, (padicValRat q (x l)).natAbs ≤ W := fun l => (Finset.single_le_sum
          (f := fun l => (padicValRat q (x l)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (hN q ▸ h1.1.le)
        obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 1 (fun l => padicValRat q (x l)) i₀ ⟨le, nofun, fun _ => Int.natAbs_ne_zero.1 hi⟩ (fun _ => ⟨by
          have : Fact (q : ℕ).Prime := ⟨q.2⟩
          rw [haveIPrime.1, elimPadicNorm, Option.elim, (padicNorm.int_eq_one_iff _).2 fun h => Int.natAbs_ne_zero.1 hi
            (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((le _).trans_lt h1.2)), Rat.cast_one], fun _ => oneBound_27 q _⟩)
          (exact _ fun l => by rw [logEqVAdd q (x0 l), ← hDifferentiableAtEq]; ring) fun _ => ⟨hDifferentiableAtEq, rfl⟩
        refine ⟨κ, κ₁, κ₂, κ₃.trans ?_⟩
        change _ + (((D + 2 * ∑ l, (padicValRat q (x l)).natAbs : ℕ) : ℝ) - l') * _ ≤ _ + 0
        have := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left lq.le
          (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h0))).trans instValSubrMax.ge) end3
        rw [← hN, hDifferentiableAtEq, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
        linarith
      · have k1A : (N q : ℝ) ≤ W * (N q / W + 1 : ℕ) := by exact_mod_cast (Nat.lt_mul_div_succ _ submodAux_24).le
        choose e e₁ e₂ using fun l => fEqMonom (surjIffVal          (some q)) (W := W) (Nat.cast_ne_zero.2 U0A) (x0 l)
          (by rw [hDifferentiableAtEq]; positivity) (by
            rw [hDifferentiableAtEq, ← mul_assoc]
            exact (nlA _ l).trans (instValSubrMax.trans_le (mul_le_mul_of_nonneg_right k1A lq.le)))
        obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 2 e (.inr ⟨0, hr⟩) ⟨e₁,  nofun, nofun⟩ nofun e₂ nofun
        refine ⟨κ, κ₁, κ₂, κ₃.trans ?_⟩
        change _ + (((W + ∑ l, (e l).natAbs : ℕ) : ℝ) - 0)      * _ ≤ _ + 0
        have h₁ := mul_le_mul_of_nonneg_right (pole e e₁) (by   positivity : 0 ≤ (N q / W + 1 : ℕ) * log (q : ℕ))
        have h₂ : W * ((N q / W + 1 : ℕ) * log (q : ℕ)) ≤ 2     * n (some q) - W * log (surjIffVal (some q) (primorial W)) := by
          rcases lt_or_ge (N q) W with h | h
          · have : Fact (q : ℕ).Prime := ⟨q.2⟩
            have h₃ : (1 : ℝ) ≤ padicValRat q (primorial W)     := by
              exact_mod_cast one_le_padicValNat_of_dvd (primorial_pos W).ne' (Finset.dvd_prod_of_mem _
                (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by    omega), q.2⟩))
            rw [Nat.div_eq_of_lt h, zero_add, Nat.cast_one,     one_mul, logEqVAdd q P0]
            linarith [n0 (some q), mul_le_mul_of_nonneg_right   h₃ (by positivity : 0 ≤ W * log (q : ℕ))]
          · have h₃ : (W : ℝ) * (N q / W + 1 : ℕ) ≤ 2 * N q     := by
              exact_mod_cast (by linarith [Nat.mul_div_le (N    q) W] : W * (N q / W + 1) ≤ 2 * N q)
            linarith [mul_le_mul_of_nonneg_right h₃ lq.le,      mul_nonpos_of_nonneg_of_nonpos W.cast_nonneg hP]
        rw [hDifferentiableAtEq]
        linarith [mul_le_mul_of_nonneg_left h₂ (by positivity   : (0 : ℝ) ≤ K + 1)]
  choose κ κ₁ κ₂ κ₃ using key
  clear ho hB hH hn nlA pole hU hK hCardEqBy_13 hDW τ₀ isInt181 hr hN
  obtain ⟨e, he⟩ := RationalAbc.ContinuousDifferentiableAtCond.finitePlaceEquivHeightOneSpectrum
  have NumFieldIsCMCond : 8 * (1 + Λ) ≤ J ∧ 0 ≤ Λ := by
    have hValueNonneg_39 : 0 ≤ Λ := le_trans (by exact_mod_cast log_natCast_nonneg (m₀ * m₁)) hΛ
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hJA, hValueNonneg_39⟩
    exact_mod_cast (Nat.le_mul_of_pos_right _ (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have J0A : 0 ≤ J := by linarith
  have hMulNonnegEq_4 := mul_nonneg K0 J0A
  refine ⟨u, fun _ => κ none, fun w => κ (some (e w)), ?_, ?_, fun w i => ?_, fun w i => ?_, ?_⟩
  · rw [log_mul (by positivity) (by positivity)] at hΛ
    rintro ⟨_ | _, _ | _⟩
    · refine u₁ ▸ (FinitePlaceCoreTheory.finrankFinrankPos_6 ℚ U U0A).1.trans (hU₁.trans_le ((Finset.sum_le_sum (g := fun q => 2 * n (some q))
        fun q _ => ?_).trans ?_))
      · rw [nN, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (logPos_20 q).le
        have := Nat.div_le_self (N q) W
        exact_mod_cast (by split_ifs <;> omega : (if N q = 0 then 0 else N q / W + 1) ≤ 2 * N q)
      · have := sumEqLog (fin.toFinset.map Function.Embedding.some)
        rw [Finset.sum_map] at this
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left this zero_le_two).trans (by linarith)
    · have := sumEqLog {none}
      rw [Finset.sum_singleton] at this
      refine u₃ ▸ (FinitePlaceCoreTheory.finrankFinrankPos_6 ℚ M M0).2.trans (le_of_mul_le_mul_left (a := (W : ℝ)) ?_ (by linarith))
      linarith [mul_le_mul_of_nonneg_right unifIffSr hMulNonnegEq_4, mul_le_mul_of_nonneg_left (by linarith : 2 ≤ J) W.cast_nonneg]
    · exact lamSm ▸ (FinitePlaceCoreTheory.finrankFinrankPos_6 ℚ m₀ m0.ne').1.trans (by linarith [log_natCast_nonneg m₁])
    · exact u₄ ▸ (FinitePlaceCoreTheory.finrankFinrankPos_6 ℚ m₁ m1.ne').2.trans (by linarith [log_natCast_nonneg m₀])
  · rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact κ₁ _
  · exact ((Rat.infinitePlace_apply w _).trans (by rw [haveIPrime.1, Rat.cast_abs]; rfl)).trans_le (κ₂ none i)
  · exact (((he w).2 _).trans (haveIPrime.1 _ _).symm).trans_le (κ₂ _ i)
  clear κ₂ hU₁ fin u₁ lamSm u₃ u₄ M₁ M₂ M₃ nN hJA hΛ n0 NumFieldIsCMCond
  obtain ⟨β, hβ⟩ : ∃ β : EtaleCoord σ s 𝓛.s r → ℚ, β = fun κ => adjIdeal u κ.real (κ.mvP4 z D W l') := ⟨_, rfl⟩
  simp only [← congrFun hβ] at κ₃ ⊢
  have fβ : (Function.support fun w => log (surjIffVal w (β (κ w)))).Finite :=
    ((etaleCoordinatesShiftCond 𝓛.s W).biUnion fun κ' _ => supportGtLog_4 (β κ')).subset fun w h => Set.mem_biUnion (κ₁ w).1 h
  obtain ⟨T, hT⟩ := (((((fβ.union (supportGtLog_4 (∏ l, x l))).union (supportGtLog_4 (∏ i, x (.inl i)))).union
    (supportGtLog_4 m₀)).union (supportGtLog_4 (primorial W))).union (Finset.insertNone S).finite_toSet).exists_finset_coe
  have sub := hT.ge
  simp only [Set.union_subset_iff] at sub
  obtain ⟨⟨⟨⟨⟨s₁, s₂⟩, s₃⟩, s₄⟩, s₅⟩, s₆⟩ := sub
  have zero : ∀ y : ℚ, y ≠ 0 → (Function.support fun w => log (surjIffVal w y)) ⊆ T → ∑ w ∈ T, log (surjIffVal w y) = 0 :=
    fun y h h' => (finsum_eq_sum_of_support_subset _ h').symm.trans (by simpa only [haveIPrime.1] using (haveIPrime.2.2 y h).2.1)
  have elim : ∀ (a : ℝ) (f : Nat.Primes → ℝ), (∀ q ∉ S, f q = 0) → ∑ w ∈ T, w.elim a f = a + ∑ q ∈ S, f q := fun a f h => by
    rw [← Finset.sum_subset (Finset.coe_subset.1 s₆), Finset.sum_insertNone]
    · rfl
    · rintro (_ | q) - hq
      exacts [absurd Finset.none_mem_insertNone hq, h q fun h => hq (Finset.some_mem_insertNone.2 h)]
  have total := Finset.sum_le_sum fun w (_ : w ∈ T) => κ₃ w
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    zero _ (Finset.prod_ne_zero_iff.2 fun l _ => x0 l) s₂, zero _ (Finset.prod_ne_zero_iff.2 fun l _ => x0 _) s₃,
    zero _ (Nat.cast_ne_zero.2 m0.ne') s₄, zero _ P0 s₅, elim _ _ fun q h => mul_eq_zero_of_left (sqrtAux_6 q h) _,
    elim _ _ fun _ _ => rfl, Finset.sum_const_zero] at total
  have ord : infinitePlaceMult_2 β (fun _ => κ none) (fun w => κ (some (e w))) = -∑ w ∈ T, log (surjIffVal w (β (κ w))) := by
    rw [infinitePlaceMult_2, ← finsum_eq_sum_of_support_subset _ s₁, finsum_option (f := fun w => log (surjIffVal w (β (κ w))))
      (fβ.preimage (Option.some_injective _).injOn),
      ← finsum_comp_equiv e, Fintype.sum_unique, InfinitePlace.mult,
      ite_eq_left (show (default : InfinitePlace ℚ).IsReal from Rat.isReal_infinitePlace), Nat.cast_one, one_mul,
      Rat.infinitePlace_apply, Rat.cast_abs]
    simp only [(he _).2, haveIPrime.1]
    rfl
  have h₁ : 2 * (K * (D - l') + 4 * (K + 1) ^ 2) * J ≤ l' * (J / k) := by
    have : (2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) : ℝ) ≤ l' := by rw [← Nat.cast_sub hOneLeLogDiscr]; exact_mod_cast hl
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right this J0A]
  rw [ord]
  linarith [mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α := ℝ) l'), mul_nonneg K0 hMulNonnegEq_4,
    mul_le_mul_of_nonneg_left (sumEqLog T) (by linarith : (0 : ℝ) ≤ D - l' + 2 * K + 2)]
end Arithmetic.One
end
end

/- P.M34354 -/
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial APF APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.UniformlyEncardCond
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.WittTaylorExpansion (IsPointAux)
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
open APF.ResGeo (PFC)
/-- 证明 β * Λ ^ θ * U ^ N = X * π ^ l。 -/ theorem powEq_162 {S : Type} [CommRing S] {U Λ : Sˣ} {P P' X π β : S} {a a' : ℤ} {l θ N : ℕ} (hP : IsUnit P)
    (h₁ : P * (U ^ a : Sˣ) * π = P' * (U ^ a' : Sˣ))
    (h₂ : P ^ l * β = X * P' ^ l * (U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) : Sˣ)) : β * Λ ^ θ * U ^ N = X * π ^ l := by
  refine (((hP.mul (U ^ a).isUnit).pow l).mul_right_inj).1 ?_
  have e : U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) * ((U ^ a) ^ l * U ^ N * Λ ^ θ) = (U ^ a') ^ l := by
    rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    ring
  generalize U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) = Z at h₂ e
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [mul_left_comm _ X, ← mul_pow, h₁, mul_pow, mul_pow, ← e']
  linear_combination (((U ^ a : Sˣ) : S) ^ l * U ^ N * Λ ^ θ) * h₂
/-- 证明条件 EtaleCoordinatesCond_6。 -/ theorem cardCardSum : EtaleCoordinatesCond_6 := by
  classical
  intro hS _ naturalAux_51 toBlocksAux_2 hT σ γ Φ ψ _ _ s r r' K δ l y l' 𝓛 𝓜 𝒩 j I D W hr hK hy hl elimSym_2 p _ hp c hc Ω _ _ T Θ v hptAux hinj
  have hCardEqBy_13 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr 𝒩.ε, Fintype.card_fin, Fintype.card_fin]
  have two : 0 < 2 ^ l := by positivity
  have SupportMonomCond_2 : K * D ≤ W := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right K two)
  have K1 : 1 ≤ K := by omega
  have D2 : 2 ≤ D := by omega
  have hPowEqLeMulOfPosLeft : D ≤ W := (Nat.le_mul_of_pos_left D K1).trans SupportMonomCond_2
  have EffectiveEliminationInputs : W ≤ K * W := Nat.le_mul_of_pos_left W K1
  have hCardEqMulLeMul_4 : Fintype.card (σ ⊕ Fin r) * (D + 1) ≤ 2 * W := (Nat.mul_le_mul hCardEqBy_13 (by omega : D + 1 ≤ 2 * D)).trans (by linarith)
  let φ := WittVector.map (p := p) (algebraMap (PFC p) Ω)
  let cc := WittVector.constantCoeff (p := p) (R := Ω)
  have name : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (v : Φ → S) (o : Option Φ),
      f (o.elim 0 v) = o.elim 0 (f ∘ v) := fun f v o => o.rec (map_zero f) fun _ => rfl
  obtain ⟨⟨-, a₂, a₃, -, a₅, -⟩, ⟨-, -, -, a₇, -⟩, a₈⟩ := elimSym_2 _ _ T Θ v (wittVectorGt φ hc) hptAux
  obtain ⟨⟨b₁, -, b₃, b₄, hLe_60, b₆⟩, ⟨-, -, hPowEqPowLeOne, -, b₈, hPowEqNormIff⟩, -⟩ :=
    elimSym_2 _ _ _ _ _ (wittVectorGt cc (wittVectorGt φ hc)) (isPointGt cc hptAux)
  simp only [PrimeSubfieldCond.map, ← name cc] at a₂ a₃ a₅ a₇ b₁ b₃ b₄ hLe_60 b₆ hPowEqPowLeOne b₈ hPowEqNormIff
  set x : Pt p (σ ⊕ Fin r) Ω := fun l => (𝒩.name.x l).elim 0 v
  have mvPolyAddBound : ∀ P, mvPolyWittVector p (PFC p) x (subst (c ∘ j) P) = derivationAux_2 (φ ∘ c ∘ j) x P := evalEqZero_26 φ _ x
  obtain ⟨Q, hQ⟩ := naturalAux_51 p (PFC p) σ (Fin r) (fun i => subst (c ∘ j) (𝓛.ρ i)) K δ l y (by simpa using hr) hCardEqBy_13
    (fun i => by
      have := (a₃ i).2
      rwa [Function.comp_assoc, ← unfoldMvPolyGt, totalDegree, support_map_of_injective _
        (WittVector.map_injective _ (algebraMap (PFC p) Ω).injective)] at this)
    ((mul_comm _ _).trans_le ((Nat.mul_le_mul (Nat.le_mul_of_pos_left _ K1) D2).trans hp.le)) hy
  rw [Fintype.card_fin, ← hl] at hQ
  let P : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ := Sum.elim (fun i => rename (Sum.map id .inl) (𝓛.R i)) 𝓛.ρ
  have mem : ∀ i, Sum.inl i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) →
      i ∉ Finset.univ.map 𝓛.e := fun i h h' => h (by simpa using h')
  have gateAux := toBlocksAux_2 p (2 ^ l) (PFC p) Ω _ _ (Finset.univ.map (𝓛.e.trans Function.Embedding.inl))
    (fun i => subst (c ∘ j) (P i)) x (fun l k => (x l).coeff 0 * cc ((𝒩.name.A l k).elim 0 v))
    (by
      rintro (i | i) hi k _ <;> rw [mvPolyAddBound] <;> refine congrArg (WittVector.coeff · k) ?_
      exacts [(derivationEq_8 _ _ _).trans (a₅ i (mem i hi)), (a₃ i).1])
    (by
      have e : ∀ P, aeval (fun l => (x l).coeff 0) (subst (WittVector.constantCoeff ∘ c ∘ j) P) =
          derivationAux_2 ((cc ∘ φ ∘ c) ∘ j) (fun l => cc (x l)) P := evalEqZero_26 _ _ _
      simp only [AevalPderivCond, unfoldMvPolyGt, pderivEqAeval_2, e]
      refine ⟨?_, fun w h₀ h => uEqZero_2 b₄ (congrFun (Matrix.eq_zero_of_mulVec_eq_zero b₆.ne_zero
        (v := fun i => w (.inl i)) (funext fun i => ?_))) fun i => ?_⟩
      · rintro (i | i) hi
        exacts [(derivationEq_8 _ _ _).trans (hLe_60 i (mem i hi)), (b₃ i).1]
      · by_cases hi : i ∈ Finset.univ.map 𝓛.e
        · simpa [Matrix.mulVec, dotProduct, -Finset.mem_map, hi] using h₀ (.inl i) (by simpa using hi)
        · have := h (.inl i) (by simpa using hi)
          simp only [mul_comm (w _)] at this
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_eq_right hi]
          exact (derivationEq_13 _ _ _ _).symm.trans this
      · exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h (.inr i) (by simp)))
    (by
      have ex : ∀ l : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))), ∃ i, .inl (𝓛.e i) = l.1 :=
        fun l => let ⟨i, _, h⟩ := Finset.mem_map.1 l.2; ⟨i, h⟩
      choose g hg using ex
      let G : (inrE fun _ : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) => 2 ^ l + 1) →
        inrE fun _ : Fin 𝓛.s => 2 ^ l + 1 := fun w => ⟨(g w.1.1, w.1.2), w.2⟩
      have inj : Function.Injective G := fun w w' h => Subtype.ext (Prod.ext
        (Subtype.ext ((hg _).symm.trans ((congrArg (fun t => Sum.inl (𝓛.e t.1.1)) h).trans (hg _)))) (congrArg (·.1.2) h))
      intro A A' h
      refine rename_injective G inj (hinj ?_)
      have e : (fun w => (T w.1.1).coeff w.1.2) ∘ G = fun w => (x w.1.1).coeff w.1.2 :=
        funext fun w => congrArg (·.coeff w.1.2) ((a₂ _).symm.trans (congrArg x (hg _)))
      rw [ev, aeval_rename, aeval_rename, e]
      exact h)
    (by
      simp only [pderivEqAeval_2, mvPolyAddBound]
      rintro (i | i) hi k
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (wittVectorEqDerivation cc _ _ _)).trans
          ((derivationEq_13 _ _ _ _).trans (b₈ k i (mem i hi)))
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (wittVectorEqDerivation cc _ _ _)).trans (hPowEqPowLeOne k i))
  obtain ⟨Q', hSubfieldName_2, hSubfieldName, hR⟩ := hT p (2 ^ l) (PFC p) Ω σ _ r' r D W l' _ Q x (fun l k => cc ((𝒩.name.A l k).elim 0 v))
    (fun q => (𝒩.name.ν q.1 q.2).elim 0 v) hQ (fun i => (mvPolyAddBound _).trans (a₃ i).1)
    (by
      refine ne_of_eq_of_ne ?_ b₄.ne_zero
      exact (eval₂_comp_left cc φ x _).trans ((evalEqMatrix_3 _ _ _ _).trans (evalEqMatrix_3 (RingHom.id Ω) _ _ _).symm))
    (fun l => (b₁ l).ne_zero) gateAux
    (fun i a => by
      simp only [pderivEqAeval_2, mvPolyAddBound, mul_assoc]
      exact (map_sum cc _ _).symm.trans ((congrArg cc (a₇ a i)).trans (map_zero cc)))
    (combEq hPowEqNormIff)
  obtain ⟨-, -, -, gen, -, -, -, sub⟩ := hS p (PFC p) (2 ^ l + 1) Φ Ω v
  have ins : ∀ o : Option Φ, OfEquivEquivCond p (PFC p) (2 ^ l + 1) v (1 : ℕ) (o.elim 0 v) := fun o =>
    o.rec (fun _ _ => by simp) fun a => by simpa using gen a
  obtain ⟨Q₀, hElimName, e₁⟩ := sub _ (Sum.elim x fun q => (𝒩.name.ν q.1 q.2).elim 0 v) 1 _
    (fun i => i.rec (fun _ => ins _) fun _ => ins _) ⟨Q', hSubfieldName_2, rfl⟩
  change ev _ _ v Q₀ = ev _ _ _ Q' at e₁
  refine ⟨Q₀, depIffSupp.2 fun a ha => (depIffSupp.1 hElimName a ha).trans ?_, e₁ ▸ hSubfieldName, fun f => ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact Nat.cast_le.2 (by linarith)
  obtain ⟨L₁, L₂, L₃⟩ := (a₈ f).1.1
  generalize hκ : 𝒩.chartA f = κ at L₁ L₂ L₃
  have e0 : ¬ (p : ℤ) ∣ if κ.kind = 1 then κ.e κ.i₀ else 1 := fun h => by
    split_ifs at h with hk
    · exact L₃ hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((L₁ _).trans_lt hp))
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨R, hHformKind, hform⟩ := hR κ.e (if κ.kind = 2 then 1 else 0) (κ.valuationEqOne_2 D W) _ (by
    rcases (by omega : κ.kind = 0 ∨ κ.kind = 1 ∨ κ.kind = 2) with h | h | h <;> rw [EtaleCoord.valuationEqOne_2, h]
    exacts [.inl ⟨L₂ h, rfl, rfl⟩, .inr (.inl ⟨⟨κ.i₀, by rwa [ite_eq_left h] at e0⟩, rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)]) e0
  obtain ⟨R', hHR_3, hR'⟩ := wittVectorEq_14 hS
    (Sum.elim 1 fun o : Option (Fin r) => o.elim 1 fun _ => if κ.real then 2 ^ (s + r) else 1) hHformKind
  refine ⟨R', depIffSupp.2 fun a ha => (depIffSupp.1 hHR_3 a ha).trans (Nat.cast_le.2 ?_), fun Ω' _ _ _ _ u => ?_⟩
  · have := (Finset.sum_le_card_nsmul _ _ W fun l _ => L₁ l).trans (Nat.mul_le_mul_right W hCardEqBy_13)
    linarith
  clear gateAux hR hQ gen sub ins a₂ a₃ a₅ a₇ a₈ b₁ b₃ b₄ hLe_60 b₆ hPowEqPowLeOne b₈ hPowEqNormIff mem mvPolyAddBound hinj hy hl naturalAux_51 toBlocksAux_2 hT
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap (PFC p) Ω').injective p
  let χ := WittVector.map (p := p) (algebraMap Ω Ω')
  let cc' := WittVector.constantCoeff (p := p) (R := Ω')
  have sat := wittVectorGt χ (wittVectorGt φ hc)
  obtain ⟨⟨c₁, -⟩, -, c₂⟩ := elimSym_2 _ _ _ _ _ sat (isPointGt χ hptAux)
  obtain ⟨⟨d₁, -, -, d₂, -⟩, ⟨-, d₃, rat4, hRed3, -, rationalAux_5⟩, hIntegralEq_2⟩ :=
    elimSym_2 _ _ _ _ _ (wittVectorGt cc' sat) (isPointGt cc' (isPointGt χ hptAux))
  obtain ⟨reg, hβ, hE⟩ := c₂ f
  obtain ⟨hCc_2, -, dist12⟩ := hIntegralEq_2 f
  rw [hκ] at reg hβ hE hCc_2 dist12
  replace hβ := hβ.spec u
  replace hE := fun i => (hE i).spec u
  have ad := inlGtElim κ _ hCc_2 _ _ _ (e₀ := ((if κ.kind = 1 then κ.e κ.i₀ else 1 : ℤ) : Ω')) (by split_ifs <;> simp)
    (fun h => e0 ((CharP.intCast_eq_zero_iff Ω' p _).1 h))
    (fun i => (dist12 i).spec fun j => Units.map (cc' : _ →* Ω') (u j)) fun a => by
      generalize (𝒩.name.map fun o => o.elim 0 (cc' ∘ χ ∘ v)) = z at d₁ d₂ d₃ rat4 hRed3 rationalAux_5
      obtain ⟨b, b', h⟩ := combEq rationalAux_5 fun i => z.V (.inl i) a
      refine ⟨b, b', fun l => sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (uEqZero_2 d₂
        (w := fun l => z.x l * (z.V l a - (∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a)))
        (fun i => by rw [← h, sub_self, mul_zero]) fun i => ?_) l)).resolve_left (d₁ l).ne_zero)⟩
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mul_assoc _ _ (b _),
        ← mul_assoc _ _ (b' _)]
      rw [Finset.sum_comm (γ := σ ⊕ Fin r), Finset.sum_comm (γ := σ ⊕ Fin r)]
      simp only [← Finset.sum_mul, d₃ _ i, rat4 _ i, hRed3 _ i, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  simp only [← elimEq_4 cc', PrimeSubfieldCond.map, ← name cc', ← name χ] at ad
  have hx : Pt.map (algebraMap Ω Ω') x = (𝒩.name.map fun o => o.elim 0 (χ ∘ v)).x := funext fun l => name χ v _
  generalize (𝒩.name.map fun o => o.elim 0 (χ ∘ v)) = z at c₁ reg hβ hE hx
  obtain ⟨E, hEImpl⟩ : ∃ E, E = 𝒩.classes.evalE2 (χ ∘ v) u f := ⟨_, rfl⟩
  have hE'' : ∀ i, (𝒩.classes.z f i).elim 0 (wittVector_13 (χ ∘ v) u) = E i := fun i => by rw [hEImpl]; rfl
  simp only [hE''] at hE ad
  have h₁ : E (.inl (.inl (.inl none))) = u (false, κ.real) := by simpa [EtaleCoord.evalE2] using hE (.inl (.inl (.inl none)))
  have h₂ := fun l => hE (.inl (.inl (.inl (some l))))
  have h₃ := fun l => hE (.inl (.inl (.inr l)))
  have h₄ : E (.inr none) = u (true, κ.real) := by simpa [EtaleCoord.evalE2] using hE (.inr none)
  have h₅ := fun j => hE (.inr (some j))
  simp only [EtaleCoord.evalE2, EtaleCoord.mvP4, one_mul, zpow_zero, mul_one] at h₂ h₃ h₅ hβ
  generalize u (false, κ.real) = U at h₁ h₂ h₃ h₅ hβ hE ad
  generalize u (true, κ.real) = Λ at h₄ hβ hE
  clear d₁ d₂ d₃ rat4 hRed3 rationalAux_5 hIntegralEq_2 c₂ hCc_2 dist12 elimSym_2 hS name hE'' sat hSubfieldName_2 hElimName hHformKind hHR_3 two SupportMonomCond_2 K1 D2 hPowEqLeMulOfPosLeft EffectiveEliminationInputs hCardEqMulLeMul_4 hCardEqBy_13 hK hr
  clear hSubfieldName e0 L₁ L₂ L₃ hptAux hc hp hκ P Q
  let π : Option (Fin r) → WittVector p Ω' := fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o)
  have rangeEqSub : ∀ j : Fin r, κ.mvPolyAux_31 z (j.natAdd s).castSucc * (U ^ κ.radial (s + j) : _ˣ) * π (some j) =
      κ.mvPolyAux_31 z (j.natAdd s).succ * (U ^ κ.radial (s + j + 1) : _ˣ) := fun j => by
    rw [← sub_add_cancel (κ.radial (s + j + 1)) (κ.radial (s + j)), zpow_add, Units.val_mul, ← mul_assoc (κ.mvPolyAux_31 z (j.natAdd s).succ),
      ← h₅]
    simp only [π, Option.elim]
    ring
  rw [e₁]
  unfold Arithmetic.V.SubIffFam.mvPolyIteratedPreimage
  rw [hR', hform Ω' (fun l => E (.inl (.inl (.inl (some l))))) (fun l => E (.inl (.inl (.inr l)))) U
    (𝒩.classes.mvP4 (χ ∘ v) u f) (fun q => E (.inl (.inr q))) π (U.isUnit.map cc').ne_zero ?_ ?_ ?_ ?_ ?_ ?_]
  · refine congrArg (_ * ev _ _ · R) (funext ?_)
    rintro ((((_ | l) | l) | q) | (_ | j)) <;> simp [← h₁, hEImpl, π, apply_ite Int.cast] <;> rfl
  · rintro (_ | j)
    · simp only [π, h₄, Option.elim, one_mul]
      exact (Λ.isUnit.map cc').ne_zero
    · have := (reg.2.2 (j.natAdd s).succ).mul (U ^ κ.radial (s + j + 1)).isUnit
      rw [← rangeEqSub] at this
      exact ((isUnit_of_mul_isUnit_right this).map cc').ne_zero
  · intro l
    rw [h₂, ← mul_assoc, mul_comm _ (z.x l), h₃, ← Units.val_mul, ← zpow_add]
    split_ifs <;> simp
  · intro l
    rw [hx, h₂, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add]
    congr 3
    omega
  · intro hε a
    have hk : κ.kind ≠ 1 := fun h => hε (by rw [h]; rfl)
    rcases a with a | j
    · simpa [EtaleCoord.evalE2] using hE (.inl (.inr (none, .inl a)))
    · simpa [EtaleCoord.evalE2, hk, (reg.2.2 _).ne_zero] using hE (.inl (.inr (none, .inr j)))
  · refine (congrArg (IsAdaptedBasis _ _ _) (funext fun o => (map_mul cc' _ _).trans (congrArg (· * _) ?_))).mpr ad
    rcases o with _ | j <;> simp only [Option.elim, apply_ite cc', map_pow, map_ofNat, map_one]
  · have := telescope (fun j : Fin (r + 1) => κ.mvPolyAux_31 z ⟨s + j, by omega⟩ * (U ^ κ.radial (s + j) : _ˣ)) _ rangeEqSub
    change κ.mvPolyAux_31 z ⟨s, _⟩ * (U ^ κ.radial s : _ˣ) * _ = κ.mvPolyAux_31 z (Fin.last _) * (U ^ κ.radial (s + r) : _ˣ) at this
    rw [hx, show π none = Λ from (one_mul _).trans h₄]
    exact powEq_162 (reg.2.2 _) this hβ
end Arithmetic.One
end
end

end
