import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates8
import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent4
import Conjectures.Goldbach.AlreadSumProduct.TangentSpaceHeights3
import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent5
import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent6
import Conjectures.Goldbach.AlreadSumProduct.ParameterDependence3
import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds4
import Conjectures.Goldbach.AlreadSumProduct.SizedDerivations2
import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds5
import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds6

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

/-! 追踪导子及其李括号的规模。按导子个数下降，估计导数矩阵的行空间。比较函数芽的深度与表示所需的规模。 -/

/- P.M57248 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.One Arithmetic.V.RationalAbc
open Fintype (card)
namespace MatrixCondCond_14
/-- 分类得两组条件等价。 -/ theorem padicNormIffPadicValRat {q : ℕ} [Fact q.Prime] (z : ℚ) : padicNorm q z ≤ 1 ↔ 0 ≤ padicValRat q z := by
  by_cases hz : z = 0
  · simp [hz]
  have hq : (1 : ℚ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  rw [padicNorm.eq_zpow_of_nonzero hz, zpow_le_one_iff_right₀ hq]
  omega
/-- 证明两组条件等价。 -/ theorem iffElim_2 (z c : ℚ) : elimPadicNorm none z ≤ c ↔ |z| ≤ c := by
  simp only [elimPadicNorm, Option.elim]
  constructor <;> intro h <;> exact_mod_cast h
/-- 证明两组条件等价。 -/ theorem padicNormIff (q : Nat.Primes) (z c : ℚ) : elimPadicNorm (some q) z ≤ c ↔ padicNorm q z ≤ c := by
  simp only [elimPadicNorm, Option.elim]
  constructor <;> intro h <;> exact_mod_cast h
/-- 证明所列各项条件。 -/ theorem mvPE {ι κ : Type} [Fintype κ] {R : ℕ} (hR : 0 < R) {x u u' : ι → ℚ} {g y y' : κ → ℚ}
    (h : ∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
      ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) (i : κ) :
    (y i = 0 ∧ y' i = 0) ∨ ∃ l, x l = g i ∧ u l = y i ∧ u' l = y' i := by
  classical
  have he : ∀ j, |(Pi.single i 1 : κ → ℤ) j| ≤ R := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  simpa [Pi.single_apply] using h _ he
/-- 整理不等式得 a * b ≤ 1。 -/ theorem zX7 {a b : ℚ} (ha : a ≤ 1) (hb0Aux : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith
end MatrixCondCond_14
open MatrixCondCond_14 in
/-- 证明条件 MatrixCondCond_14。 -/ theorem ballHu : MatrixCondCond_14 := by
  intro _ ball ι κ _ _ w R x u u' I g y y' hR hx hu hu' hg hk hk' hc
  classical
  obtain ⟨-, hball⟩ := ball ι x hx
  have one : (w.elim (1 : ℝ) fun _ => (1 : ℝ)) = 1 := by cases w <;> rfl
  have hy : ∀ i, elimPadicNorm w (y i) ≤ 1 ∧ elimPadicNorm w (y' i) ≤ 1 := by
    intro i
    rcases mvPE hR hc i with ⟨h0, h0Aux⟩ | ⟨l, hxl, hul, hH0_2⟩
    · rw [h0, h0Aux]
      cases w <;> simp [elimPadicNorm]
    · have a := (((hball w 1 u).1 hu l).1 (hxl ▸ hg i))
      have a' := (((hball w 1 u').1 hu' l).1 (hxl ▸ hg i))
      rw [one] at a a'
      exact ⟨hul ▸ a, hH0_2 ▸ a'⟩
  rcases w with _ | q
  ·
    have hr : ∀ (v : ι → ℚ), CoeffCond_6 none 1 x v → ∀ l, |v l / x l| ≤ 1 := fun v hvAux l =>
      (iffElim_2 _ 1).1 (by exact_mod_cast hvAux l)
    have hyqImpl : ∀ i, |y i| ≤ 1 ∧ |y' i| ≤ 1 := fun i =>
      ⟨(iffElim_2 _ 1).1 (by exact_mod_cast (hy i).1),
        (iffElim_2 _ 1).1 (by exact_mod_cast (hy i).2)⟩
    have key : |∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))| ≤ 2 * card κ := by
      calc |∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))|
          ≤ ∑ i, |y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : κ, (2 : ℚ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc |y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))|
              ≤ |y' i * (u (I i) / x (I i))| + |y i * (u' (I i) / x (I i))| := abs_sub _ _
            _ = |y' i| * |u (I i) / x (I i)| + |y i| * |u' (I i) / x (I i)| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 + 1 * 1 := by
              gcongr
              exacts [(hyqImpl i).2, hr u hu _, (hyqImpl i).1, hr u' hu' _]
            _ = 2 := by norm_num
        _ = 2 * card κ := by simp [mul_comm]
    have := (iffElim_2 _ (2 * card κ)).2 key
    simpa using this
  ·
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hyqImpl : ∀ i, padicNorm q (y i) ≤ 1 ∧ padicNorm q (y' i) ≤ 1 := fun i =>
      ⟨(padicNormIff q _ 1).1 (by exact_mod_cast (hy i).1),
        (padicNormIff q _ 1).1 (by exact_mod_cast (hy i).2)⟩
    have hgq : ∀ i, padicNorm q (g i) ≤ 1 := fun i => (padicNormIff q _ 1).1 (by exact_mod_cast hg i)
    simp only [Option.elim]
    split_ifs with hR'
    ·
      have hl : ∀ v : ι → ℚ, CoeffCond_6 (some q) 1 x v → ∃ c : ℚ, ∀ l,
          padicNorm q (v l / x l - c * padicValRat q (x l)) ≤ 1 := by
        intro v hvAux
        obtain ⟨c, -, hc⟩ := hvAux
        exact ⟨c, fun l => (padicNormIffPadicValRat _).2 (hc l)⟩
      obtain ⟨c, hα⟩ := hl u hu
      obtain ⟨c', hα'⟩ := hl u' hu'
      set e : κ → ℤ := fun i => padicValRat q (x (I i)) with he
      set α : κ → ℚ := fun i => u (I i) / x (I i) - c * e i with hLogEq_17
      set α' : κ → ℚ := fun i => u' (I i) / x (I i) - c' * e i with expSpace
      have split : ∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i))) =
          ∑ i, (y' i * α i - y i * α' i) + (c * ∑ i, e i * y' i - c' * ∑ i, e i * y i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hLogEq_17, expSpace]
        ring
      have sumEqMul : ∀ (v : ι → ℚ) (b : ℚ), ∑ i, g i * (v (I i) / x (I i)) = 0 →
          (∀ l, padicNorm q (v l / x l - b * padicValRat q (x l)) ≤ 1) →
          padicNorm q (b * ∑ i, e i * g i) ≤ 1 := by
        intro v b hvAux hb
        have : b * ∑ i, e i * g i = -∑ i, g i * (v (I i) / x (I i) - b * e i) := by
          have h2 : ∑ i, g i * (v (I i) / x (I i) - b * e i) = ∑ i, g i * (v (I i) / x (I i)) -
              b * ∑ i, e i * g i := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h2, hvAux]; ring
        rw [this, padicNorm.neg]
        refine padicNorm.sum_le' (fun i _ => ?_) zero_le_one
        rw [padicNorm.mul]
        simpa using zX7 (hgq i) (padicNorm.nonneg _) (hb (I i))
      have hT : padicNorm q (∑ i, (y' i * α i - y i * α' i)) ≤ 1 := by
        refine padicNorm.sum_le' (fun i _ => ?_) zero_le_one
        refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
        · exact zX7 (hyqImpl i).2 (padicNorm.nonneg _) (hα (I i))
        · exact zX7 (hyqImpl i).1 (padicNorm.nonneg _) (hα' (I i))
      have hB : padicNorm q (c * ∑ i, e i * y' i - c' * ∑ i, e i * y i) ≤ 1 := by
        rcases hc e (fun i => hR' i) with ⟨h0, h0Aux⟩ | ⟨l, hxl, hul, hH0_2⟩
        · simp [h0, h0Aux]
        · have hxu : ∀ v : ι → ℚ, v l = x l * (v l / x l - c * padicValRat q (x l) +
              c * padicValRat q (x l)) := fun v => by
            rw [sub_add_cancel, mul_div_cancel₀ _ (hx l)]
          have hIsUnitEqHxu : ∀ v : ι → ℚ, v l = x l * (v l / x l - c' * padicValRat q (x l) +
              c' * padicValRat q (x l)) := fun v => by
            rw [sub_add_cancel, mul_div_cancel₀ _ (hx l)]
          have eq : c * ∑ i, e i * y' i - c' * ∑ i, e i * y i =
              (c * x l) * (u' l / x l - c' * padicValRat q (x l)) -
                (c' * x l) * (u l / x l - c * padicValRat q (x l)) := by
            rw [← hul, ← hH0_2]
            conv_lhs => rw [hIsUnitEqHxu u', hxu u]
            ring
          have hcx : padicNorm q (c * x l) ≤ 1 := by rw [hxl]; exact sumEqMul u c hk hα
          have hPadicNormEqHk : padicNorm q (c' * x l) ≤ 1 := by rw [hxl]; exact sumEqMul u' c' hk' hα'
          rw [eq]
          refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
          · exact zX7 hcx (padicNorm.nonneg _) (hα' l)
          · exact zX7 hPadicNormEqHk (padicNorm.nonneg _) (hα l)
      have hS : padicNorm q (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤ 1 := by
        rw [split]; exact padicNorm.nonarchimedean.trans (max_le hT hB)
      exact_mod_cast (padicNormIff q _ 1).2 hS
    ·
      have hr : ∀ (v : ι → ℚ), CoeffCond_6 (some q) 1 x v → ∀ l, padicNorm q (v l / x l) ≤ (q : ℕ) := fun v hvAux l =>
        (padicNormIff q _ _).1 (by exact_mod_cast ((hball (some q) 1 v).1 hvAux l).2)
      have hq : (0 : ℚ) ≤ (q : ℕ) := Nat.cast_nonneg _
      have key : padicNorm q (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤ (q : ℕ) := by
        refine padicNorm.sum_le' (fun i _ => ?_) hq
        refine padicNorm.sub.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
        · simpa using mul_le_mul (hyqImpl i).2 (hr u hu (I i)) (padicNorm.nonneg _) zero_le_one
        · simpa using mul_le_mul (hyqImpl i).1 (hr u' hu' (I i)) (padicNorm.nonneg _) zero_le_one
      have := (padicNormIff q _ _).2 key
      exact_mod_cast this
end Arithmetic.V.SharpForm
end
end

/- P.M12053 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Height Arithmetic.V.EffectiveForm
open Fintype (card)
namespace LangCond_12
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 L ≤ size L。 -/ theorem szBd3 (L : ℕ) : L ≤ size L :=
  Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
/-- 证明 dimA a k 为正。 -/ theorem dimPos (a k : ℕ) : 0 < dimA a k := by unfold dimA; positivity
/-- 证明 dimA a k ≤ dimA a k'。 -/ theorem dimBound_2 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimA a k ≤ dimA a k' :=
  Nat.pow_le_pow_right (by omega) h
/-- 证明有界非零多项式关系的存在性。 -/ theorem exceptionalAux {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  refine ⟨H, hH, ?_, hz⟩
  unfold BddDegA at hb ⊢
  exact ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 证明 a ^ 2 ≤ arithmeticAux_35 a β。 -/ theorem powBoundAux_646 (a β : ℕ) : a ^ 2 ≤ arithmeticAux_35 a β := by
  unfold arithmeticAux_35
  calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.lt_two_pow_self.le
/-- 证明 arithmeticAux_35 a β 为正。 -/ theorem valuePos_283 (a β : ℕ) : 0 < arithmeticAux_35 a β := by
  unfold arithmeticAux_35
  positivity
/-- 估计 arithmeticAux_35 a β 的上界。 -/ theorem unfoldLeRflLe_4 (hM : LogFinInfCond) (a β : ℕ) : arithmeticAux_35 a β ≤ arithmeticExplicitInequalities_2 a β := by
  unfold arithmeticExplicitInequalities_2
  exact (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
/-- 证明 depth a β 为正。 -/ theorem depthPos (hM : LogFinInfCond) (a β : ℕ) : 0 < depth a β := by
  unfold depth
  exact Nat.mul_pos (dimPos _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1
/-- 以 depth a β 作为左端的上界。 -/ theorem dimLeDepth (hM : LogFinInfCond) (a β : ℕ) : dimA (arithmeticExplicitInequalities_2 a β) 3 ≤ depth a β := by
  unfold depth
  exact (dimBound_2 _ (by norm_num)).trans
    (Nat.le_mul_of_pos_right _ (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1)
/-- 以 depthAux_12 a β 作为左端的上界。 -/ theorem depthBound_9 (hM : LogFinInfCond) {a β n : ℕ} (hn : n ≤ a ^ 2) :
    depth a β ^ (2 * n + 2) * arithmeticExplicitInequalities_2 a β ≤ depthAux_12 a β := by
  unfold depthAux_12
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (depthPos hM a β) (by omega))
/-- 证明 a ^ 2 ≤ depthAux_12 a β。 -/ theorem powBoundAux_1011 (hM : LogFinInfCond) (a β : ℕ) : a ^ 2 ≤ depthAux_12 a β :=
  ((powBoundAux_646 a β).trans (unfoldLeRflLe_4 hM a β)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (depthPos hM a β)))
end LangCond_12
open LangCond_12 in
/-- 证明条件 LangCond_12。 -/ theorem unfoldHJdef : LangCond_12 := by
  unfold LangCond_12
  intro hMin _ sumElimAux_5 hM depthAux_20 hTypeAux_9
  unfold NumFieldMvPolyCond_112
  intro F σ _ _ _ _ a β r R x V hP hJA
  generalize hJdef : ∑ i, logHeight₁ (x (.inl i)) = J at hJA ⊢
  have hdim : card σ + finrank ℚ F ≤ a := by
    unfold CardFinrankCond at hP
    exact hP.1
  have hτ : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hBallMembership : a ^ 2 ≤ arithmeticExplicitInequalities_2 a β := (powBoundAux_646 a β).trans (unfoldLeRflLe_4 hM a β)
  have hpos : 0 < arithmeticExplicitInequalities_2 a β := (valuePos_283 a β).trans_le (unfoldLeRflLe_4 hM a β)
  have hE := depthBound_9 (β := β) hM hτ
  obtain ⟨germ17, hs0, hMaxNonnegEqBy⟩ := sumElimAux_5.2
  have h0 := hMaxNonnegEqBy (arithmeticExplicitInequalities_2 a β) (arithmeticExplicitInequalities_2 a β)
    (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * arithmeticExplicitInequalities_2 a β) J le_rfl hpos
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (sizeBound_2 hE)) hJA)
  obtain ⟨𝒢', ε, c, X', L', -, -, hL', -, hc, hT, maxNonneg_10⟩ :=
    depthAux_20 germ17 (arithmeticExplicitInequalities_2 a β) 2 (arithmeticExplicitInequalities_2 a β) (depth a β) J (σ × Fin (finrank ℚ F)) (minpolyInl x)
      (by rw [hs0, zero_add]; exact hτ.trans hBallMembership) (dimLeDepth hM a β) h0
  have isPreconnected12 : ∀ k, 𝒢'.T k ∈ Set.range c := by
    intro k
    apply hT
    rintro ⟨i, -⟩
    have := i.isLt
    omega
  have hh : ∀ k, logHeight₁ (minpolyInl x k) ≤ 2 * J := by
    rintro ⟨i, m⟩
    have hminAux := hMin F (x (.inl i)) m
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    simp only [AbcStatement.ht, finrank_self, Nat.cast_one, div_one] at hminAux
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at hminAux
    have hi : logHeight₁ (x (.inl i)) ≤ J :=
      hJdef ▸ Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (x (.inl j))) (Finset.mem_univ i)
    have ha : (finrank ℚ F : ℝ) ≤ J := by
      refine le_trans ?_ hJA
      exact_mod_cast (show finrank ℚ F ≤ 2 ^ size (depthAux_12 a β) by
        calc finrank ℚ F ≤ a ^ 2 := (by omega : finrank ℚ F ≤ a).trans (Nat.le_self_pow (by norm_num) a)
          _ ≤ depthAux_12 a β := powBoundAux_1011 hM a β
          _ ≤ size (depthAux_12 a β) := szBd3 _
          _ ≤ 2 ^ size (depthAux_12 a β) := Nat.lt_two_pow_self.le)
    change logHeight₁ ((minpoly ℚ (x (.inl i))).coeff m) ≤ 2 * J
    linarith
  rcases hTypeAux_9 F σ a β X' L' r J R x V 𝒢' c hP maxNonneg_10 isPreconnected12 (fun k => ⟨(hc k).1, (hc k).2, hh k⟩) with hx | hx
  · left
    refine exceptionalAux (Nat.pow_le_pow_right (by norm_num) (sizeBound_2 ?_)) hx
    calc depth a β * L' ≤ depth a β * (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 1) * arithmeticExplicitInequalities_2 a β) :=
          Nat.mul_le_mul_left _ hL'
      _ = depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * arithmeticExplicitInequalities_2 a β := by ring
      _ ≤ depthAux_12 a β := hE
  · exact Or.inr hx
end Arithmetic.V.SharpForm
end
end

/- P.M87502 -/
section
namespace Arithmetic.V.SharpForm
open MvPolynomial Height
namespace MvPolyBddDegreeCond_11
/-- 估计 mulHeight₁ ((N : ℚ) / D) 的上界。 -/ theorem mulHeightLeMax_2 (N : ℤ) (D : ℕ) (hD : 0 < D) :
    mulHeight₁ ((N : ℚ) / D) ≤ max (N.natAbs : ℝ) D := by
  have hq : (N : ℚ) / D = Rat.divInt N D := by rw [Rat.divInt_eq_div]; simp
  have hnum : ((N : ℚ) / D).num.natAbs ≤ N.natAbs := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    rw [hq]
    exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd N (by exact_mod_cast hD.ne')) hN
  have hden : ((N : ℚ) / D).den ≤ D := by
    rw [hq]
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast hD) (Rat.den_dvd N D)
  rw [Rat.mulHeight₁_eq_max]
  push_cast
  exact max_le_max (by exact_mod_cast hnum) (by exact_mod_cast hden)
end MvPolyBddDegreeCond_11
open MvPolyBddDegreeCond_11 in
/-- 证明条件 MvPolyBddDegreeCond_11。 -/ theorem numDen_6 : MvPolyBddDegreeCond_11 := by
  intro γ _ g P y hP
  obtain ⟨hdegAux, hsum⟩ := hP
  set n : γ → ℤ := fun k => (y k).num
  set d : γ → ℕ := fun k => (y k).den
  set H : γ → ℝ := fun k => mulHeight₁ (y k)
  have hH : ∀ k, H k = max ((n k).natAbs : ℝ) (d k) := fun k => by
    simp only [H, n, d, Rat.mulHeight₁_eq_max]; push_cast; rfl
  have exp149 : ∀ k, 1 ≤ H k := fun k => one_le_mulHeight₁ _
  have hn : ∀ k, |(n k : ℝ)| ≤ H k := fun k => by
    rw [hH]; simp [Nat.cast_natAbs, Int.cast_abs]
  have hd : ∀ k, (d k : ℝ) ≤ H k := fun k => by rw [hH]; exact le_max_right _ _
  have hDPos : ∀ k, 0 < d k := fun k => (y k).den_pos
  have hle : ∀ a ∈ P.support, ∀ k, a k ≤ g := fun a ha k =>
    ((Finsupp.le_degree k a).trans (le_totalDegree ha)).trans hdegAux
  set D : ℕ := ∏ k, d k ^ g
  have hD : 0 < D := Finset.prod_pos fun k _ => pow_pos (hDPos k) g
  set N : ℤ := ∑ a ∈ P.support, P.coeff a * ∏ k, n k ^ a k * (d k : ℤ) ^ (g - a k)
  have hvalAux : aeval y P = (N : ℚ) / D := by
    have hy : ∀ k, y k = (n k : ℚ) / d k := fun k => (Rat.num_div_den (y k)).symm
    rw [aeval_def, eval₂_eq']
    simp only [N, D]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_div_assoc, ← Finset.prod_div_distrib, algebraMap_int_eq, eq_intCast]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    have hdk : (d k : ℚ) ≠ 0 := by exact_mod_cast (hDPos k).ne'
    obtain ⟨e, he⟩ : ∃ e, g = a k + e := ⟨g - a k, by have := hle a ha k; omega⟩
    rw [hy k, show g - a k = e by omega, he, pow_add]
    field_simp
    rw [← mul_pow, div_mul_cancel₀ _ hdk]
  have carrierAux_20 : 0 ≤ ∏ k, H k ^ g := Finset.prod_nonneg fun k _ => pow_nonneg (zero_le_one.trans (exp149 k)) g
  have hNle : (N.natAbs : ℝ) ≤ 2 ^ g * ∏ k, H k ^ g := by
    rw [Nat.cast_natAbs]
    simp only [N]
    push_cast
    calc |∑ a ∈ P.support, (P.coeff a : ℝ) * ∏ k, (n k : ℝ) ^ a k * (d k : ℝ) ^ (g - a k)|
        ≤ ∑ a ∈ P.support, |(P.coeff a : ℝ)| * ∏ k, H k ^ g := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
          rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
          calc |(n k : ℝ)| ^ a k * (d k : ℝ) ^ (g - a k) ≤ H k ^ a k * H k ^ (g - a k) := by
                gcongr
                · exact hn k
                · exact hd k
            _ = H k ^ g := by rw [← pow_add, Nat.add_sub_cancel' (hle a ha k)]
      _ = (∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ)) * ∏ k, H k ^ g := by
          rw [Finset.sum_mul]; simp [Nat.cast_natAbs]
      _ ≤ 2 ^ g * ∏ k, H k ^ g := by
          refine mul_le_mul_of_nonneg_right ?_ carrierAux_20
          exact_mod_cast hsum
  have hDle : (D : ℝ) ≤ 2 ^ g * ∏ k, H k ^ g := by
    have h1 : (D : ℝ) ≤ ∏ k, H k ^ g := by
      simp only [D]
      push_cast
      exact Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => pow_le_pow_left₀ (by positivity) (hd k) g
    calc (D : ℝ) ≤ 1 * ∏ k, H k ^ g := by rw [one_mul]; exact h1
      _ ≤ 2 ^ g * ∏ k, H k ^ g := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) carrierAux_20
  have hmainA : mulHeight₁ (aeval y P) ≤ 2 ^ g * ∏ k, H k ^ g := by
    rw [hvalAux]; exact (mulHeightLeMax_2 N D hD).trans (max_le hNle hDle)
  have hpos : ∀ k, 0 < H k := fun k => mulHeight₁_pos _
  calc logHeight₁ (aeval y P) ≤ Real.log (2 ^ g * ∏ k, H k ^ g) :=
        Real.log_le_log (mulHeight₁_pos _) hmainA
    _ = g * Real.log 2 + g * ∑ k, logHeight₁ (y k) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_prod (fun k _ => by positivity), Finset.mul_sum]
        simp [Real.log_pow, H, logHeight₁_eq_log_mulHeight₁]
    _ ≤ g * (1 + ∑ k, logHeight₁ (y k)) := by
        have : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        nlinarith [show (0 : ℝ) ≤ g from by positivity]
end Arithmetic.V.SharpForm
end

/- P.M99872 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
/-- 逐项验证 LinearRelationZerosFramesData 所需的条件。 -/ theorem linearArith : LinearRelationZerosFramesData where
  linear := Arithmetic.PolynomialElimination.existsEquivFinRange
  relation := Arithmetic.PolynomialElimination.systemAux
  zeros := Arithmetic.PolynomialElimination.hlocNoethHzero
  rank := Arithmetic.PolynomialElimination.boundedDegreeMvPoly_14
  small := PolynomialElimination.arithmeticLiftCond
  transfer := Arithmetic.PolynomialElimination.oneBoundBddDegree
  degree := hstepDen
  witness := arithmeticVariants_14
  explicitConstantsForm := arithmeticVariants_11
  traces := finrankFinrankPos_30
  fderivEq_2 := hstepHsizeInlUniv
  fields := hstepHcoordHcoordHspan
/-- 证明条件 NumFieldCardCond_3。 -/ theorem powGt_99 (s : BGtHeightRootFramesData) (a : ℕ) (lift : EffectiveLogDerivatives.TopologicalSpaceENNRealCond.CharZeroPointCond)
    (minpoly : CardAbs.MvPolyAlgIndependent_2) (place : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_14) (mulEq_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5)
    (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) : NumFieldCardCond_3 a (exLogCard a 9) fun g => 2 ^ exLogCard a 9 g :=
  powGt_62 s a linearArith lift minpoly place mulEq_31 ext
end Arithmetic.Variants.TowerComparisons.SubEqCases
end
end

/- P.M27636 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
namespace LiftCond_10
open SizedCommutatorApplyTheory
/-- 证明 L + 2 * dimA a k ≤ dimA a' 11 * L。 -/ theorem dimBound_41 {a a' k L : ℕ} (ha : a ≤ a') (hk : k ≤ 10) (hL : 1 ≤ L) :
    L + 2 * dimA a k ≤ dimA a' 11 * L := by
  have h1 : dimA a k ≤ dimA a' 10 := dimBound_8 ha hk
  have h2 : dimA a' 11 = 1000 * (a' + 1) * dimA a' 10 := dimEq_5 a' 10
  have h3 : 1 ≤ dimA a' 10 := oneLeLog_3 a' 10
  have h4 : 3 * dimA a' 10 ≤ dimA a' 11 := by rw [h2]; nlinarith
  nlinarith
/-- 估计 dimA a' 9 * (L + dimA a' 1) 的上界。 -/ theorem dimBound_26 {a' L : ℕ} (hL : 1 ≤ L) : dimA a' 9 * (L + dimA a' 1) ≤ dimA a' 11 * L := by
  have h1 : dimA a' 9 * dimA a' 1 = dimA a' 10 := (dimEq_6 a' 9 1).symm
  have h2 : dimA a' 11 = 1000 * (a' + 1) * dimA a' 10 := dimEq_5 a' 10
  have h3 : dimA a' 9 ≤ dimA a' 10 := dimBound_2 a' (by norm_num)
  have h4 : 2 * dimA a' 10 ≤ dimA a' 11 := by rw [h2]; nlinarith [oneLeLog_3 a' 10]
  nlinarith
/-- 以 2 ^ size (dimA a' 11 * L) 作为左端的上界。 -/ theorem clogLeExp {a' L : ℕ} (h1 : 1 ≤ a') (h : a' ≤ L) :
    a' ^ 2 * (a' + 2) * (2 * size (L + dimA a' 6) + 4 * a') ≤ 2 ^ size (dimA a' 11 * L) := by
  set P := L + dimA a' 6 with hPdef
  have hP2 : 2 ≤ P := by have := oneLeLog_3 a' 6; omega
  have hPL : P + 1 ≤ dimA a' 11 * L := by
    have := dimBound_41 (a := a') (k := 6) le_rfl (by norm_num) (by omega : 1 ≤ L)
    have := oneLeLog_3 a' 6
    omega
  set Q := 2 ^ P with hQEqAdd
  have hMapSubLeEq : 4 ≤ Q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP2
  have hS : size P = 2 ^ Q := rfl
  have hPQ : P < Q := Nat.lt_two_pow_self
  have hAddLeS : Q < 2 ^ Q := Nat.lt_two_pow_self
  have haS : a' ≤ 2 ^ Q := by omega
  have hbound : a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by
    rw [hS]
    have hS1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
    have e1 : a' ^ 2 ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left haS 2
    have e2 : a' + 2 ≤ 3 * 2 ^ Q := by omega
    have e3A : 2 * 2 ^ Q + 4 * a' ≤ 6 * 2 ^ Q := by omega
    calc a' ^ 2 * (a' + 2) * (2 * 2 ^ Q + 4 * a') ≤ (2 ^ Q) ^ 2 * (3 * 2 ^ Q) * (6 * 2 ^ Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3A
      _ = 18 * (2 ^ Q) ^ 4 := by ring
      _ ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by norm_num; exact Nat.mul_le_mul_right _ (by norm_num)
  have hexpAux : 4 * Q + 5 ≤ 2 ^ (2 * Q) := by
    have : Q + 1 ≤ 2 ^ Q := hAddLeS
    calc 4 * Q + 5 ≤ (Q + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hsize : 2 ^ (2 * Q) ≤ size (dimA a' 11 * L) := by
    have : size (P + 1) = 2 ^ (2 * Q) := by
      simp only [size, hQEqAdd, pow_succ]; ring_nf
    rw [← this]; exact sizeBound_2 hPL
  calc a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := hbound
    _ = 2 ^ (4 * Q + 5) := by rw [← pow_mul, ← pow_add, mul_comm Q 4, add_comm]
    _ ≤ 2 ^ 2 ^ (2 * Q) := Nat.pow_le_pow_right (by norm_num) hexpAux
    _ ≤ 2 ^ size (dimA a' 11 * L) := Nat.pow_le_pow_right (by norm_num) hsize
/-- 证明 6 ≤ logAux_15 r a。 -/ theorem logBound_610 (r a : ℕ) : 6 ≤ logAux_15 r a := by
  have h3 : 3 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 3 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 6 ≤ 2 ^ 3 := by norm_num
    _ ≤ logAux_15 r a     := Nat.pow_le_pow_right (by norm_num) h3
variable {𝒢 : Germ ℚ}
/-- 证明 x 非零。 -/ theorem xNeZero_3 {K F : Type} [Field K] [Field F] (z : PtA K F) {x : K} (h : z.val x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply h
  unfold PtA.val
  simp only [z.A.zero_mem, dite_true]
  exact map_zero z.φ
/-- 归纳得 (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x。 -/ theorem finset_sum_derivation_apply {K α : Type} [Field K] [CharZero K] (s : Finset α) (g : α → Derivation ℚ K K) (x : K) :
    (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]
/-- 归纳得 D (MvPolynomial.aeval y P) = 0。 -/ theorem mvPolyEqZero_39 {K γ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (y : γ → K)
    (hy : ∀ k, D (y k) = 0) (P : MvPolynomial γ ℤ) : D (MvPolynomial.aeval y P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ K) z, D.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, hp, hy, smul_zero, smul_zero, add_zero]
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtRow_5 (hR : CharZeroGermCond) (hgateAux : PrimeCharPCond_4) {a X L : ℕ} {ι : Type} [Fintype ι]
    (f : ι → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.MidMask a X L 2) (h2' : 𝒢.MidMask a X (L + dimA a 2) 2)
    (hf : 𝒢.NormalizedUnitProximity a X L f) (hD : LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D f).row) :
    LinearIndependent 𝒢.K (Matrix.of fun i l => 𝒢.D i (f l)).row := by
  have hreg : ∀ i l, 𝒢.CoeffEvalH X (L + dimA a 2) ((Matrix.of fun i l => 𝒢.D i (f l)) i l) := fun i l =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) h2 (hf.2 l).1 (fun j => (lawsAux hR 𝒢 hX).2 i j)
  have hrank := (hgateAux ℚ 𝒢 a X (L + dimA a 2) h2').1 (Fin 𝒢.s) ι _ hf.1 hreg
  rw [linearIndependent_iff_card_eq_finrank_span] at hD ⊢
  rw [Set.finrank] at hD ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hD ⊢
  rw [← hrank]
  exact hD
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentRow_3 (hR : CharZeroGermCond) (hgateAux : PrimeCharPCond_4) (finrankAux_22 : CharZeroGermCond_2)
    (hC : CharZeroDerivationCond_10) {a X L r n : ℕ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (I : Fin r → ι)
    (y : Fin n → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.MidMask a X L 2) (h2' : 𝒢.MidMask a X (L + dimA a 2) 2)
    (h3 : 𝒢.MidMask a X L 3) (hf : 𝒢.NormalizedUnitProximity a X L f) (hD : LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D f).row)
    (hb : 𝒢.Eval2 X L v u) (hr : r ≤ a) (hn : n ≤ a) (hjacImpl : matrixDet_2 v (f ∘ I) ≠ 0)
    (hy : ∀ k, 𝒢.CoeffEvalH X L (y k) ∧ ∀ i, v i (y k) = 0) (halg : MvPolyBddDegreeCond_4 a y (f ∘ I) f) :
    LinearIndependent ℚ (𝒢.mvPIffEval u y).row := by
  have ht : 𝒢.NormalizedUnitProximity a X L (f ∘ I) := ⟨by simpa using hr, fun k => hf.2 (I k)⟩
  have hvAux : 𝒢.LeadInlCarrier X L v := arithmeticAux_89 hb.1 Sum.inl Sum.inl_injective
  obtain ⟨P, hP⟩ := finrankAux_22 ℚ 𝒢 a X L (Fin r) (f ∘ I) v h3 ht hvAux hjacImpl
  dsimp only at hP
  have hSpanGtWithLp := hP.2.2.2.2.1
  have ht0Aux : ∀ k, f (I k) ≠ 0 := fun k => xNeZero_3 _ (ht.2 k).2
  have hSumIff_2 : ∀ i k, (∑ b, P i b • v b) (f (I k)) = 0 ↔ i ≠ k := by
    intro i k
    have := hSpanGtWithLp i k
    simp only [Function.comp_apply] at this
    rw [this]
    split_ifs with h <;> simp [h, ht0Aux]
  have hSumEq_60 : ∀ i k, (∑ b, P i b • v b) (y k) = 0 := by
    intro i k
    rw [finset_sum_derivation_apply]
    simp [(hy k).2]
  have hkill : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ k, d (y k) = 0) → (∀ i, d (f (I i)) = 0) → d = 0 := by
    intro d hdy hdt
    have hdfImpl : ∀ l, d (f l) = 0 := by
      intro l
      obtain ⟨G, -, hG, oneLeExpExp⟩ := halg l
      exact valueEqZero_569 hC y (f ∘ I) (fun i => ∑ b, P i b • v b) hSumIff_2 hSumEq_60 G hG (f l) oneLeExpExp d hdy hdt
    have hzeroA := (Fintype.linearIndependent_iff.1 (linearIndependentGtRow_5 hR hgateAux f hX h2 h2' hf hD))
      (fun i => d (𝒢.T i)) (by
        funext l
        have := congrArg (fun e : Derivation ℚ 𝒢.K 𝒢.K => e (f l)) ((hR ℚ 𝒢 0 0 0).2.2.1 d)
        simp only [finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, hdfImpl l] at this
        simp [Finset.sum_apply, Matrix.row, this])
    exact dEqZero hR 𝒢 d hzeroA
  have hN : LinearIndependent 𝒢.K (Matrix.of fun b k => u b (y k)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hValueNonneg_46 : ∀ k, (∑ b, c b • u b) (y k) = 0 := by
      intro k
      have := congrFun hc k
      simpa [finset_sum_derivation_apply, Finset.sum_apply, Matrix.row] using this
    have hd := hkill ((∑ b, c b • u b) - ∑ i, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b)
      (fun k => by simp [hValueNonneg_46 k, hSumEq_60])
      (fun k => by
        have hk := fun i => hSpanGtWithLp i k
        simp only [Function.comp_apply] at hk
        rw [Derivation.sub_apply, finset_sum_derivation_apply Finset.univ
          (fun i => ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b) (f (I k))]
        simp only [Derivation.smul_apply, smul_eq_mul, hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [div_mul_cancel₀ _ (ht0Aux k), sub_self])
    have he := sub_eq_zero.1 hd
    have hA : ∑ b' : Fin r, (-∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') • v b' =
        -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b := by
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    have hsum : ∑ j, (Sum.elim (fun b' : Fin r => -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') c j) •
        Sum.elim v u j = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hA, neg_add_eq_zero]
      exact he.symm
    have hCombE := Fintype.linearIndependent_iff.1 hb.1.1 _ hsum
    intro b
    exact hCombE (Sum.inr b)
  have hDimEq_10 : ∀ b k, 𝒢.CoeffEvalH X (L + dimA a 2) ((Matrix.of fun b k => u b (y k)) b k) := fun b k =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (y k) (u b) h2 (hy k).1 (fun i => hb.1.2 (Sum.inr b) i)
  have hrank := (hgateAux ℚ 𝒢 a X (L + dimA a 2) h2').1 β (Fin n) _ (by simpa using hn) hDimEq_10
  rw [linearIndependent_iff_card_eq_finrank_span] at hN ⊢
  rw [Set.finrank] at hN ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hN ⊢
  change _ = (Matrix.map (Matrix.of fun b k => u b (y k)) 𝒢.z.val).rank
  rw [hrank]
  exact hN
/-- 证明 1 ≤ J。 -/ theorem oneLeJ {J T : ℝ} {X : ℕ} (hX : 2 ≤ X) (hT : 2 ≤ T) (hJA : T * Real.log X ≤ J) : 1 ≤ J := by
  have hLogEqLogLeLog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hLog3 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith
/-- 证明 h ≤ 3 * g ^ 2 * J。 -/ theorem hLePow_5 {g a J h s : ℝ} (hh : h ≤ g * Real.log 2 + 2 * g * s) (hs : s ≤ a * J) (hagImpl : a ≤ g)
    (hg : 1 ≤ g) (hJA : 1 ≤ J) : h ≤ 3 * g ^ 2 * J := by
  have hl2Aux : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : g * Real.log 2 ≤ g ^ 2 * J := by nlinarith
  have h2 : 2 * g * s ≤ 2 * g ^ 2 * J := by
    have e1 : 2 * g * s ≤ 2 * g * (a * J) := mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : 2 * g * (a * J) ≤ 2 * g * (g * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hagImpl (by linarith)) (by linarith)
    have e3A : 2 * g * (g * J) = 2 * g ^ 2 * J := by ring
    linarith
  linarith
/-- 证明 N * (3 * g ^ 2 * J) ≤ a' * J。 -/ theorem addLeMul_10 {N g a' J : ℝ} (hN : N ≤ 2 * g) (hg : 6 ≤ g) (hPowBound_78 : g ^ 4 ≤ a') (hJA : 0 ≤ J) :
    N * (3 * g ^ 2 * J) ≤ a' * J := by
  have h1 : N * (3 * g ^ 2 * J) ≤ 2 * g * (3 * g ^ 2 * J) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 6 * g ^ 3 ≤ g ^ 4 := by
    have : 0 ≤ g ^ 3 := by positivity
    nlinarith
  have h3 : 2 * g * (3 * g ^ 2 * J) = 6 * g ^ 3 * J := by ring
  have h4 : 6 * g ^ 3 * J ≤ a' * J := mul_le_mul_of_nonneg_right (h2.trans hPowBound_78) hJA
  linarith
/-- 证明 J / a' ≤ 2 * J / k + nβ * S。 -/ theorem powLeMin_3 {J k a' nβ S B : ℝ} (hk : 0 < k) (hka : k ≤ a') (filter54 : 0 ≤ nβ) (hβ : nβ ≤ a') (hS : -B ≤ S)
    (hB : 0 ≤ B) (hPowLeJ_5 : a' ^ 2 * B ≤ J) : J / a' ≤ 2 * J / k + nβ * S := by
  have ha' : 0 < a' := hk.trans_le hka
  have hJA : 0 ≤ J := le_trans (by positivity) hPowLeJ_5
  have h1 : nβ * (-B) ≤ nβ * S := mul_le_mul_of_nonneg_left hS filter54
  have h2 : -(a' * B) ≤ nβ * (-B) := by nlinarith
  have h3 : 2 * J / a' ≤ 2 * J / k := div_le_div_of_nonneg_left (by linarith) hk hka
  have h4 : a' * B ≤ J / a' := by
    rw [le_div_iff₀ ha']; nlinarith
  have h5 : 2 * J / a' = J / a' + J / a' := by ring
  linarith
/-- 以 J 作为左端的上界。 -/ theorem logLeJ_3 {a' : ℕ} {J lx placeValEq T : ℝ} (hLogLeLx : Real.log 2 ≤ lx) (ha' : 1 ≤ (a' : ℝ))
    (hT : (a' : ℝ) ^ 2 * (a' + 2) * (2 * placeValEq + 4 * a') ≤ T) (hJA : T * lx ≤ J) :
    (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (placeValEq * lx) + 2 * Real.log (a' + 1))) ≤ J := by
  have hLog3 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLogEqLogNonneg_20 : 0 ≤ lx := by linarith
  have hLogLeAdd_3 : Real.log (a' + 1) ≤ 2 * a' * lx := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a' + 1)
    nlinarith
  have hB : (a' + 2) * (2 * (placeValEq * lx) + 2 * Real.log (a' + 1)) ≤ (a' + 2) * (2 * placeValEq + 4 * a') * lx := by
    have : (0 : ℝ) ≤ a' + 2 := by positivity
    nlinarith
  calc (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (placeValEq * lx) + 2 * Real.log (a' + 1)))
      ≤ (a' : ℝ) ^ 2 * ((a' + 2) * (2 * placeValEq + 4 * a') * lx) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a' : ℝ) ^ 2 * (a' + 2) * (2 * placeValEq + 4 * a') * lx := by ring
    _ ≤ T * lx := mul_le_mul_of_nonneg_right hT hLogEqLogNonneg_20
    _ ≤ J := hJA
/-- 证明右端非负。 -/ theorem logNonneg_7 {M : ℕ} (hM : 1 ≤ M) (a' : ℕ) :
    0 ≤ ((a' : ℝ) + 2) * (2 * Real.log M + 2 * Real.log (a' + 1)) := by
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h2 : 0 ≤ Real.log ((a' : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a' : (0 : ℝ) ≤ a')])
  positivity
end LiftCond_10
/-- 证明条件 LiftCond_10。 -/ theorem liftCond_47 : LiftCond_10 := by
  intro hP hB hR hgateAux finrankAux_22 hC hM hlength germAux_20 𝒢 a a' k X L r J ι β _ _ _ f v u hk hka hsbAux algebraMapAux_156 hlength_3 halg hSphereMem
  obtain ⟨hlev, hGerm_5, hb, -⟩ := hlength_3
  obtain ⟨I, n, y, hjacImpl, hna, hy, hyh, hIsAlgEqBy⟩ := halg
  have hHbasis : 𝒢.s ≤ a' := algebraMapAux_156.1
  have hHbasis_2 : a' ≤ L := algebraMapAux_156.2.1
  have hL0Aux : 0 < L := algebraMapAux_156.2.2.1
  have hX : 2 ≤ X := algebraMapAux_156.2.2.2.1
  have hDimEq_6 := (hR ℚ 𝒢 a' X L).2.2.2.2.2.2 _ J algebraMapAux_156
  have hCardEqFintypeCardLeFinrank : 𝒢.s ≤ card ι := by
    have := hGerm_5.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsa : 𝒢.s ≤ a := hCardEqFintypeCardLeFinrank.trans hlev.1.1
  have hagImpl : a ≤ logAux_15 r a := (hM.1 r r a a le_rfl le_rfl).2.2.1
  have hGcdEqLeOfDvd : 6 ≤ logAux_15 r a := LiftCond_10.logBound_610 r a
  have hg2 : logAux_15 r a ^ 2 ≤ a' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hsbAux
  have hAddBound_25 : logAux_15 r a ≤ a' := (Nat.le_self_pow (by norm_num) _).trans hsbAux
  have h2g : 2 * logAux_15 r a ≤ a' := by
    have : 2 * logAux_15 r a ≤ logAux_15 r a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hLeRflEq_4 : a ≤ a' := hagImpl.trans hAddBound_25
  have hSubNeAbsZero : 1 ≤ a' := by omega
  have hβ : card β ≤ a' := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hr : r ≤ a := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hR2Impl : 𝒢.MidMask a X L 2 := (hDimEq_6.2 a L 0 hsa (hLeRflEq_4.trans hHbasis_2) hL0Aux).2.1 2
    (by have := LiftCond_10.dimBound_41 (k := 2) hLeRflEq_4 (by norm_num) hL0Aux; omega)
  have hDepthEqBy_2 : 𝒢.MidMask a X (L + dimA a 2) 2 := (hDimEq_6.2 a (L + dimA a 2) 0 hsa (by omega) (by omega)).2.1 2
    (by have := LiftCond_10.dimBound_41 (k := 2) hLeRflEq_4 (by norm_num) hL0Aux; omega)
  have hR3 : 𝒢.MidMask a X L 3 := (hDimEq_6.2 a L 0 hsa (hLeRflEq_4.trans hHbasis_2) hL0Aux).2.1 3
    (by have := LiftCond_10.dimBound_41 (k := 3) hLeRflEq_4 (by norm_num) hL0Aux; omega)
  have hDimEqAdd : 𝒢.MidMask a' X L 6 := (hDimEq_6.2 a' L 0 hHbasis hHbasis_2 hL0Aux).2.1 6
    (by have := LiftCond_10.dimBound_41 (k := 6) (le_refl a') (by norm_num) hL0Aux; omega)
  have hrows := LiftCond_10.linearIndependentRow_3 hR hgateAux finrankAux_22 hC f v u I y hX hR2Impl hDepthEqBy_2 hR3 hlev.1 hGerm_5 hb hr hna
    hjacImpl hy hIsAlgEqBy
  obtain ⟨N, τ, hCardinalEq_2⟩ := hlength ℚ 𝒢 a a' X L r ι (Fin n) β f y I v u hg2 hsa hDimEqAdd hlev.1 hb (by simpa using hna)
    (fun k => ⟨(hy k).1, _, rfl⟩) (fun k => ⟨_, rfl⟩) (fun i k => (hy k).2 i) hjacImpl hrows hIsAlgEqBy
  dsimp only at hCardinalEq_2
  obtain ⟨hτ, hunits, hHunitsHlifts, hlifts⟩ := hCardinalEq_2
  have hM1 : 1 ≤ X ^ size (L + dimA a' 6) := Nat.one_le_pow _ _ (by omega)
  have hLiftCondEq := LiftCond_10.cardLog_3 (𝒢.z.val ∘ f)
    (𝒢.z.val ∘ fun l => MvPolynomial.aeval y (τ l)) (𝒢.mvPIffEval v f) (𝒢.mvPIffEval u f)
    (𝒢.mvPIffEval u fun l => MvPolynomial.aeval y (τ l)) (2 * J / k) (LiftCond_10.elimLog a' (X ^ size (L + dimA a' 6)))
    (LiftCond_10.elimLogNeZero a' _ hM1) (LiftCond_10.supportGtElimLog a' _)
    (fun w c hc => LiftCond_10.existsCoeffCondElimLog hP hB hM1 f _ v u (fun l => (hlev.1.2 l).2)
      (fun l => (hunits.2 l).2) hlifts w c hc) hSphereMem
  have hJ1 : 1 ≤ J := by
    refine LiftCond_10.oneLeJ hX ?_ hDimEq_6.1
    have : 2 ≤ 2 ^ size (dimA a' 11 * L) :=
      Nat.le_self_pow (by have := SizedCommutatorApplyTheory.sizeBound_4P2377 (dimA a' 11 * L); omega) 2
    exact_mod_cast this
  have carrier15 : ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ a' * J := by
    have hyA : ∀ k, y k ∈ 𝒢.z.A := fun k => (hy k).1.1
    have honeA : ∀ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ 3 * (logAux_15 r a : ℝ) ^ 2 * J := by
      intro l
      rw [(LiftCond_10.mvPolyEq_3 𝒢.z y hyA (τ l)).2]
      exact LiftCond_10.hLePow_5 (LiftCond_10.logHeightLeFinrank_7 (hτ l) _) hyh (by exact_mod_cast hagImpl)
        (by exact_mod_cast (by omega : 1 ≤ logAux_15 r a)) hJ1
    calc ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l)))
        ≤ ∑ _l : Fin N, 3 * (logAux_15 r a : ℝ) ^ 2 * J := Finset.sum_le_sum fun l _ => honeA l
      _ = N * (3 * (logAux_15 r a : ℝ) ^ 2 * J) := by simp
      _ ≤ a' * J := LiftCond_10.addLeMul_10 (by exact_mod_cast (by simpa using hunits.1 : N ≤ 2 * logAux_15 r a))
          (by exact_mod_cast hGcdEqLeOfDvd) (by exact_mod_cast hsbAux) (by linarith only [hJ1])
  have hgate := germAux_20 𝒢 a' X (L + dimA a' 1) J (Fin N) (Fin r) β (fun l => MvPolynomial.aeval y (τ l)) v u
    (by omega) ((hDimEq_6.2 a' (L + dimA a' 1) _ hHbasis (by omega) (by omega)).1 (LiftCond_10.dimBound_26 hL0Aux))
    ⟨SizedCommutatorApplyTheory.lenAux_2 (by omega) h2g le_rfl le_rfl hunits, carrier15⟩
    ⟨SizedCommutatorApplyTheory.sizedAux_5 (by omega) le_rfl (by omega) hb.1, hb.2⟩
    (fun i l => LiftCond_10.mvPolyEqZero_39 (v i) y (fun k => (hy k).2 i) (τ l)) hHunitsHlifts
  apply hgate
  refine LiftCond_10.germAux_3 ?_ hLiftCondEq
  have hPowLeJ_5 := LiftCond_10.logLeJ_3 (a' := a') (J := J) (lx := Real.log X) (placeValEq := size (L + dimA a' 6))
    (T := ((2 ^ size (dimA a' 11 * L) : ℕ) : ℝ)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    (by exact_mod_cast hSubNeAbsZero) (by exact_mod_cast LiftCond_10.clogLeExp hSubNeAbsZero hHbasis_2) hDimEq_6.1
  have hMeasureLeAdd : Real.log ((X ^ size (L + dimA a' 6) : ℕ) : ℝ) = size (L + dimA a' 6) * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← hMeasureLeAdd] at hPowLeJ_5
  have hB0 := LiftCond_10.logNonneg_7 hM1 a'
  exact LiftCond_10.powLeMin_3 (by exact_mod_cast hk) (by exact_mod_cast hka.trans hLeRflEq_4) (Nat.cast_nonneg _)
    (by exact_mod_cast hβ) (LiftCond_10.logBound_344 a' _ hM1) hB0 hPowLeJ_5
end Arithmetic.V.SharpForm
end
end

/- P.M36899 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.RationalAbc Arithmetic.V.SharpForm.ArithCond_122 Arithmetic.V.SharpForm.SizedCommutatorApplyTheory Submodule
open Fintype (card)
/-- 证明条件 ArithCond_122。 -/ theorem hbasisInrDsimp : ArithCond_122 := by
  intro hbasisInr hCS hR hL 𝒢 a X L κ μ _ _ f g v
  dsimp only
  intro pNat_3 hU hg hvAux hinv hg1 hsurj hinj
  classical
  set W := Submodule.span 𝒢.K (Set.range v) with hWdef
  have hsa : 𝒢.s ≤ a := pNat_3.1
  have hALeL : a ≤ L := pNat_3.2.1
  have hX : 2 ≤ X := pNat_3.2.2.1
  have hX1 : 1 ≤ X := by omega
  obtain ⟨i₀, hi₀⟩ := hg1
  have ha1Aux : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨i₀⟩
    have := hU.1
    omega
  have memComplSingletonIff : 20 ≤ dimA a 2 := by
    unfold dimA
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 1000 ≤ 1000 * (a + 1)) 2)
  have hc4Impl : 20 * dimA a 2 ≤ dimA a 4 := by
    rw [show 4 = 2 + 2 from rfl, dimEq_6]
    exact Nat.mul_le_mul_right _ memComplSingletonIff
  have hMaxEqLeMaxRight_4 : dimA a 1 ≤ dimA a 2 := dimBound_2 a (by norm_num)
  have hDimEqDimBound_2 : dimA a 0 ≤ dimA a 2 := dimBound_2 a (by norm_num)
  have mono : ∀ {L₁ L₂ : ℕ} {x : 𝒢.K}, L₁ ≤ L₂ → 𝒢.CoeffEvalH X L₁ x → 𝒢.CoeffEvalH X L₂ x :=
    fun h hx => sizedAux_2 hX1 le_rfl h hx
  have hmul : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.CoeffEvalH X L₁ x → 𝒢.CoeffEvalH X L₁ y →
      𝒢.CoeffEvalH X (L₁ + dimA a 1) (x * y) := fun h => ArithCond_122.polynomialEq_5 hR hsa h hX ha1Aux
  have hsub : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.CoeffEvalH X L₁ x → 𝒢.CoeffEvalH X L₁ y →
      𝒢.CoeffEvalH X (L₁ + dimA a 1) (x - y) := fun h => ArithCond_122.dimAux_12 hR hsa h hX ha1Aux
  have hsum : ∀ {L₁ : ℕ} (t : κ → 𝒢.K), a ≤ L₁ → (∀ i, 𝒢.CoeffEvalH X L₁ (t i)) →
      𝒢.CoeffEvalH X (L₁ + dimA a 1) (∑ i, t i) := fun t h ht => ArithCond_122.cardMembership_4 hR hsa h hX hU.1 t ht
  have hderAux : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) {x : 𝒢.K}, (∀ j, 𝒢.CoeffEvalH X L (d (𝒢.T j))) → 𝒢.CoeffEvalH X L x →
      𝒢.CoeffEvalH X (L + dimA a 2) (d x) := fun d x hd hx =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 x d (ArithCond_122.sizeDim pNat_3 le_rfl (by omega)) hx hd
  have hFinitePlace_2 : ∀ i, 𝒢.CoeffEvalH X (L + 1) (f i)⁻¹ := fun i =>
    ((hR ℚ 𝒢 a X L).2.2.2.2.1 (f i) (ArithCond_122.sizeDim pNat_3 le_rfl (by omega)) (hU.2 i).1).2
  have expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ j, d (𝒢.T j) • 𝒢.D j := (hR ℚ 𝒢 a X L).2.2.1
  have hLawsEq : 𝒢.LeadInlCarrier X L 𝒢.D := lawsAux hR 𝒢 hX
  have hq : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) i, 𝒢.CoeffEvalH X (L + dimA a 2) (d (f i)) →
      𝒢.CoeffEvalH X (L + 2 * dimA a 2) (d (f i) / f i) := fun d i h => by
    rw [div_eq_mul_inv]
    exact mono (by omega) (hmul (by omega) h (mono (by omega) (hFinitePlace_2 i)))
  have hDerivationDim_2 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.CoeffEvalH X (L + dimA a 2) (d (f i))) →
      𝒢.CoeffEvalH X (L + 4 * dimA a 2) (aevalAux_2 f g d) := fun d h =>
    mono (by omega) (hsum (L₁ := L + 3 * dimA a 2) _ (by omega) fun i =>
      mono (by omega) (hmul (L₁ := L + 2 * dimA a 2) (by omega) (mono (by omega) (hg i)) (hq d i (h i))))
  have hDerivationDim : ∀ d d' : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.CoeffEvalH X (L + dimA a 2) (d (f i))) →
      (∀ i, 𝒢.CoeffEvalH X (L + dimA a 2) (d (g i))) → (∀ i, 𝒢.CoeffEvalH X (L + dimA a 2) (d' (f i))) →
      (∀ i, 𝒢.CoeffEvalH X (L + dimA a 2) (d' (g i))) → 𝒢.CoeffEvalH X (L + 5 * dimA a 2) (submodDerivation f g d d') :=
    fun d d' hdfImpl torsionPoints hdfImpl_2 hMaxEqBy_3 =>
    mono (by omega) (hsum (L₁ := L + 4 * dimA a 2) _ (by omega) fun i =>
      mono (by omega) (hsub (L₁ := L + 3 * dimA a 2) (by omega)
        (mono (by omega) (hmul (L₁ := L + 2 * dimA a 2) (by omega) (mono (by omega) (hMaxEqBy_3 i)) (hq d i (hdfImpl i))))
        (mono (by omega) (hmul (L₁ := L + 2 * dimA a 2) (by omega) (mono (by omega) (torsionPoints i)) (hq d' i (hdfImpl_2 i))))))
  have hDf : ∀ j i, 𝒢.CoeffEvalH X (L + dimA a 2) (𝒢.D j (f i)) := fun j i => hderAux _ (hLawsEq.2 j) (hU.2 i).1
  have hCastSuccEq : ∀ j i, 𝒢.CoeffEvalH X (L + dimA a 2) (𝒢.D j (g i)) := fun j i => hderAux _ (hLawsEq.2 j) (hg i)
  have hvf : ∀ b i, 𝒢.CoeffEvalH X (L + dimA a 2) (v b (f i)) := fun b i => hderAux _ (hvAux.2 b) (hU.2 i).1
  have hValEq_4 : ∀ b i, 𝒢.CoeffEvalH X (L + dimA a 2) (v b (g i)) := fun b i => hderAux _ (hvAux.2 b) (hg i)
  obtain ⟨nu, u, hHVspanSizeDim, hVspan⟩ := ((hL ℚ 𝒢 a X L (ArithCond_122.sizeDim pNat_3 le_rfl (by omega))).2.2 μ v hvAux).2.2 Empty
    (fun m => m.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with hVdef
  have hDmem : ∀ j, 𝒢.D j ∈ Submodule.span 𝒢.K (Set.range V) := fun j => (hVspan (𝒢.D j)).2 fun m => m.elim
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (hDmem j)
  have hDimEq_9 : ∀ j x, 𝒢.CoeffEvalH X (L + 2 * dimA a 2) (cf j x) := fun j x => by
    have h := ((hL ℚ 𝒢 a X (L + dimA a 2) (ArithCond_122.sizeDim pNat_3 (by omega) (by omega))).2.2 _ V hHVspanSizeDim).2.1 (cf j)
      (fun i => by rw [hcf j]; exact mono (by omega) (hLawsEq.2 j i)) x
    exact mono (by omega) h
  obtain ⟨AnalyticOnNhdMetricCond, hBD⟩ : ∃ AnalyticOnNhdMetricCond : Fin 𝒢.s → μ → 𝒢.K, ∀ j b, AnalyticOnNhdMetricCond j b = submodDerivation f g (𝒢.D j) (v b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨natDenominatorAux_2, natDenominatorAux_3⟩ : ∃ natDenominatorAux_2 : Fin nu → Fin 𝒢.s → 𝒢.K, ∀ k j, natDenominatorAux_2 k j = cf j (.inr k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hPowEq_86, hAeval_6⟩ : ∃ hPowEq_86 : Fin 𝒢.s → 𝒢.K, ∀ j, hPowEq_86 j = aevalAux_2 f g (𝒢.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨hExpand, hExpand_2⟩ : ∃ hExpand : μ × μ → Fin 𝒢.s → 𝒢.K, ∀ p j,
      hExpand p j = AnalyticOnNhdMetricCond j p.1 * aevalAux_2 f g (v p.2) - AnalyticOnNhdMetricCond j p.2 * aevalAux_2 f g (v p.1) := ⟨_, fun _ _ => rfl⟩
  have hProjectiveVarietiesBound : ∀ k j, 𝒢.CoeffEvalH X (L + 7 * dimA a 2) (natDenominatorAux_2 k j) := fun k j => by
    rw [natDenominatorAux_3]; exact mono (by omega) (hDimEq_9 j _)
  have hDimEq_7 : ∀ j, 𝒢.CoeffEvalH X (L + 7 * dimA a 2) (hPowEq_86 j) := fun j => by
    rw [hAeval_6]; exact mono (by omega) (hDerivationDim_2 _ (hDf j))
  have hAr : ∀ p j, 𝒢.CoeffEvalH X (L + 7 * dimA a 2) (hExpand p j) := fun p j => by
    have hB : ∀ b, 𝒢.CoeffEvalH X (L + 5 * dimA a 2) (AnalyticOnNhdMetricCond j b) := fun b => by
      rw [hBD]; exact hDerivationDim _ _ (hDf j) (hCastSuccEq j) (hvf b) (hValEq_4 b)
    rw [hExpand_2]
    exact mono (by omega) (hsub (L₁ := L + 6 * dimA a 2) (by omega)
      (mono (by omega) (hmul (L₁ := L + 5 * dimA a 2) (by omega) (hB _) (mono (by omega) (hDerivationDim_2 _ (hvf p.2)))))
      (mono (by omega) (hmul (L₁ := L + 5 * dimA a 2) (by omega) (hB _) (mono (by omega) (hDerivationDim_2 _ (hvf p.1))))))
  have hDEqSum : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ x, (∑ j, cf j x * d (𝒢.T j)) • V x := fun d => by
    conv_lhs => rw [expand d]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hSubmodEq_19 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ W ↔ ∀ k, ∑ j, natDenominatorAux_2 k j * d (𝒢.T j) = 0 := by
    intro d
    simp only [natDenominatorAux_3]
    constructor
    · intro hW k
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (𝒢.T j)) - Sum.elim e 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← hDEqSum d, Fintype.sum_sum_type]
        simp [hVdef, he]
      have := Fintype.linearIndependent_iff.1 hHVspanSizeDim.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [hDEqSum d, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) ?_
      simp [h]
  have hAevalEqSum : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, aevalAux_2 f g d = ∑ j, hPowEq_86 j * d (𝒢.T j) := by
    intro d
    conv_lhs => rw [expand d]
    rw [← derivationEqAeval_4, map_sum]
    simp only [map_smul, derivationEqAeval_4, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hAeval_6, mul_comm]
  have hSumEq_14 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) b, derivationAux_28 f g d (v b) = ∑ j, AnalyticOnNhdMetricCond j b * d (𝒢.T j) := by
    intro d b
    conv_lhs => rw [expand d]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, derivationEqSubmodDerivation, hBD, mul_comm]
  have hAevalEq_103 : ∀ e : μ → 𝒢.K, aevalAux_2 f g (∑ b, e b • v b) = ∑ b, e b * aevalAux_2 f g (v b) := fun e => by
    rw [← derivationEqAeval_4, map_sum]
    simp only [map_smul, derivationEqAeval_4, smul_eq_mul]
  obtain ⟨w₀, hHsurjSingle, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have hAevalEq_116 : aevalAux_2 f g w₀ = 1 := by
    simp only [aevalAux_2, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ b, aevalAux_2 f g (v b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hHsurjSingle
    rw [← he, hAevalEq_103] at hAevalEq_116
    simp [hcon] at hAevalEq_116
  have ha₀' : derivationAux_26 f g (v a₀) ≠ 0 := by rwa [derivationEqAeval_4]
  obtain ⟨H, hH⟩ : ∃ H, H = W ⊓ LinearMap.ker (derivationAux_26 f g) := ⟨_, rfl⟩
  have hHEqSpan : H = span 𝒢.K (Set.range v) ⊓ LinearMap.ker (derivationAux_26 f g) := hH
  have hkerH : ∀ d ∈ H, aevalAux_2 f g d = 0 := fun d hd => by
    rw [hH] at hd
    simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd).2
  have hDerivation_7 : ∀ d, d ∈ H ↔ (∀ k, ∑ j, natDenominatorAux_2 k j * d (𝒢.T j) = 0) ∧ ∑ j, hPowEq_86 j * d (𝒢.T j) = 0 := fun d => by
    rw [hH, Submodule.mem_inf, LinearMap.mem_ker, derivationEqAeval_4, hSubmodEq_19, hAevalEqSum]
  have hDerivation_4 : ∀ d b b', ∑ j, hExpand (b, b') j * d (𝒢.T j) =
      derivationAux_28 f g d (v b) * aevalAux_2 f g (v b') - derivationAux_28 f g d (v b') * aevalAux_2 f g (v b) := by
    intro d b b'
    rw [hSumEq_14 d b, hSumEq_14 d b', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hExpand_2]; ring
  have placeCond_2 : ∀ d, (d ∈ H ∧ ∀ x ∈ H, derivationAux_28 f g d x = 0) ↔
      ((∀ k, ∑ j, natDenominatorAux_2 k j * d (𝒢.T j) = 0) ∧ ∑ j, hPowEq_86 j * d (𝒢.T j) = 0) ∧
        ∀ p, ∑ j, hExpand p j * d (𝒢.T j) = 0 := by
    intro d
    have hk := spanIffMul (derivationAux_28 f g) (derivationAux_26 f g) v ha₀' d
    rw [← hHEqSpan] at hk
    simp only [derivationEqAeval_4] at hk
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨(hDerivation_7 d).1 hd, fun p => by rw [hDerivation_4]; exact hk.1 h p.1 p.2⟩
    · rintro ⟨hd, h⟩
      exact ⟨(hDerivation_7 d).2 hd, hk.2 fun b b' => by rw [← hDerivation_4]; exact h (b, b')⟩
  obtain ⟨nR, mvP95, hMvPolyDim_3, hSubmodEq_37⟩ := ((hL ℚ 𝒢 a X (L + 7 * dimA a 2)
    (ArithCond_122.sizeDim pNat_3 (by omega) (by omega))).2.2 (Fin 0) (fun x => x.elim0)
    ⟨linearIndependent_empty_type, fun x => x.elim0⟩).2.2 ((Fin nu ⊕ Unit) ⊕ (μ × μ))
    (Sum.elim (Sum.elim natDenominatorAux_2 fun _ => hPowEq_86) hExpand)
    (by rintro ((k | _) | p) i; exacts [hProjectiveVarietiesBound k i, hDimEq_7 i, hAr p i]) (fun _ x => x.elim0)
  have hClosedBallEqClosedBallSubsetBall : ∀ d, d ∈ span 𝒢.K (Set.range mvP95) ↔ d ∈ H ∧ ∀ x ∈ H, derivationAux_28 f g d x = 0 := by
    have hr : Set.range (Sum.elim (fun x : Fin 0 => x.elim0) mvP95) = Set.range mvP95 := by
      rw [Set.Sum.elim_range]
      simp
    intro d
    rw [← hr, hSubmodEq_37, placeCond_2]
    constructor
    · intro h
      exact ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ((k | _) | p)
      exacts [h1 k, h2, h3 p]
  have hSpecEqFromSpec : 𝒢.LeadInlCarrier X (L + 8 * dimA a 2) mvP95 := by
    have := arithmeticAux_89 hMvPolyDim_3 Sum.inr Sum.inr_injective
    exact ⟨this.1, fun x i => mono (by omega) (this.2 x i)⟩
  have hSubsetSpanEq_2 : ∀ x, mvP95 x ∈ H := fun x => ((hClosedBallEqClosedBallSubsetBall _).1 (subset_span ⟨x, rfl⟩)).1
  obtain ⟨mulIdentityNatAbs_2, w, hHHspanDim, hHspan⟩ := ((hL ℚ 𝒢 a X (L + 8 * dimA a 2)
    (ArithCond_122.sizeDim pNat_3 (by omega) (by omega))).2.2 _ mvP95 hSpecEqFromSpec).2.2 (Fin nu ⊕ Unit) (Sum.elim natDenominatorAux_2 fun _ => hPowEq_86)
    (by rintro (k | _) i; exacts [mono (by omega) (hProjectiveVarietiesBound k i), mono (by omega) (hDimEq_7 i)])
    (by
      intro m x
      have := (hDerivation_7 (mvP95 x)).1 (hSubsetSpanEq_2 x)
      rcases m with k | _
      exacts [this.1 k, this.2])
  have hSubmodEq_72 : span 𝒢.K (Set.range (Sum.elim mvP95 w)) = H := by
    ext d
    rw [hHspan, hDerivation_7]
    constructor
    · intro hm
      exact ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · rintro ⟨h1, h2⟩ (k | _)
      exacts [h1 k, h2]
  have hElimEqSubsetSpan : ∀ x, Sum.elim mvP95 w x ∈ H := fun x => hSubmodEq_72 ▸ subset_span ⟨x, rfl⟩
  have hkerAux : ∀ x, derivationAux_26 f g (Sum.elim mvP95 w x) = 0 := fun x => by
    rw [derivationEqAeval_4]; exact hkerH _ (hElimEqSubsetSpan x)
  have hElimEq_4 := linearIndependentAux_18 (derivationAux_26 f g) (Sum.elim (Sum.elim mvP95 w) fun _ : Unit => v a₀)
    hHHspanDim.1 hkerAux ha₀'
  have hbspanImpl := spanEqW (derivationAux_26 f g) W (Sum.elim (Sum.elim mvP95 w) fun _ : Unit => v a₀)
    (hSubmodEq_72.trans hH) (subset_span ⟨a₀, rfl⟩ : v a₀ ∈ span 𝒢.K (Set.range v)) ha₀'
  obtain ⟨r₀, c₀, b₀, hr₀, hc₀, hExpand_7, hExpand_3, hExpand_5, hExpand_8, hExpand_6, hExpand_9, hExpand_4⟩ :=
    hCS 𝒢.K κ W f g hinv ⟨i₀, hi₀⟩ hsurj hinj
  have memSpanPair : span 𝒢.K (Set.range (b₀ ∘ Sum.inl)) = H := by
    rw [spanEq_106 (derivationAux_26 f g) b₀ (fun x => by rw [derivationEqAeval_4]; exact hExpand_8 x)
      (by rwa [derivationEqAeval_4]), hExpand_3, hH]
  have hAevalEq_220 : ∀ x y, x ∈ H → y ∈ H → aevalAux_2 f g ⁅x, y⁆ = derivationAux_28 f g x y := fun x y hx hy => by
    rw [derivationEqSubmodDerivation]
    exact hbasisInr 𝒢.K κ f g x y (hkerH x hx) (hkerH y hy)
  have hInlEqSubsetSpan : ∀ y, b₀ (.inl y) ∈ H := fun y => memSpanPair ▸ subset_span ⟨y, rfl⟩
  have hInlEq_71 : ∀ x y, derivationAux_28 f g (b₀ (.inl (.inl x))) (b₀ (.inl y)) = 0 := fun x y =>
    (hAevalEq_220 _ _ (hInlEqSubsetSpan _) (hInlEqSubsetSpan _)).symm.trans (hExpand_9 x y)
  have schemeAt_5 : (Matrix.of fun c c' => derivationAux_28 f g (b₀ (.inl (.inr c))) (b₀ (.inl (.inr c')))).det ≠ 0 := by
    convert hExpand_4 using 2
    ext c c'
    exact (hAevalEq_220 _ _ (hInlEqSubsetSpan _) (hInlEqSubsetSpan _)).symm
  have hSpanEq_4 : span 𝒢.K (Set.range mvP95) = span 𝒢.K (Set.range ((b₀ ∘ Sum.inl) ∘ Sum.inl)) := by
    ext d
    rw [spanIff_4 (derivationAux_28 f g) (b₀ ∘ Sum.inl) hInlEq_71 schemeAt_5 d, memSpanPair, hClosedBallEqClosedBallSubsetBall]
  have hLinearIndependentEqInlInjective_2 : LinearIndependent 𝒢.K (b₀ ∘ Sum.inl) := hExpand_7.comp _ Sum.inl_injective
  have hLinearIndependentEqInlInjective : LinearIndependent 𝒢.K ((b₀ ∘ Sum.inl) ∘ Sum.inl) := hLinearIndependentEqInlInjective_2.comp _ Sum.inl_injective
  have hnR : nR = r₀ := by
    have h1 := finrank_span_eq_card hSpecEqFromSpec.1
    rw [hSpanEq_4, finrank_span_eq_card hLinearIndependentEqInlInjective] at h1
    simpa using h1.symm
  have hnCImpl : nR + mulIdentityNatAbs_2 = r₀ + c₀ := by
    have h1 := finrank_span_eq_card hHHspanDim.1
    rw [hSubmodEq_72, ← memSpanPair, finrank_span_eq_card hLinearIndependentEqInlInjective_2] at h1
    simpa using h1.symm
  refine ⟨nR, mulIdentityNatAbs_2, Sum.elim (Sum.elim mvP95 w) fun _ => v a₀, ⟨hElimEq_4, ?_⟩, hbspanImpl,
    ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ha₀, ?_, ?_⟩⟩
  · rintro ((x | x) | _) i
    · exact mono (by omega) (hHHspanDim.2 (.inl x) i)
    · exact mono (by omega) (hHHspanDim.2 (.inr x) i)
    · exact mono (by omega) (hvAux.2 a₀ i)
  · rw [hbspanImpl]
    exact hinv
  · show ArithCond_18 (span 𝒢.K (Set.range mvP95))
    rw [hSpanEq_4]
    exact hExpand_5
  · intro x
    exact hkerH _ (hElimEqSubsetSpan x)
  · intro x y
    show aevalAux_2 f g ⁅mvP95 x, Sum.elim mvP95 w y⁆ = 0
    rw [hAevalEq_220 _ _ (hSubsetSpanEq_2 x) (hElimEqSubsetSpan y)]
    exact ((hClosedBallEqClosedBallSubsetBall _).1 (subset_span ⟨x, rfl⟩)).2 _ (hElimEqSubsetSpan y)
  · have key := matNeZero4 (derivationAux_28 f g) (Sum.elim mvP95 w) hHHspanDim.1
      (fun d => by rw [Sum.elim_comp_inl, hSubmodEq_72, hClosedBallEqClosedBallSubsetBall]) fun x _ y _ => derivationEq_42 f g x y
    convert key using 2
    ext c c'
    exact hAevalEq_220 _ _ (hElimEqSubsetSpan (.inr c)) (hElimEqSubsetSpan (.inr c'))
end Arithmetic.V.SharpForm
end
end

/- P.M11811 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
open Fintype (card)
namespace LiftBoundCondCond_2
/-- 证明条件 ComputableFactorialCond x V U₁ Λ。 -/ private lemma hfinSupport (hPL : ModularFormHeights.NumFieldPlaceCond) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (rationalAux_7 : ℚ) (Λ : ℝ) (hValueNeZero_35 : rationalAux_7 ≠ 0)
    (hS : PolyNatDegreeCond_2 x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => rationalAux_7)) : ComputableFactorialCond x V U₁ Λ := by
  classical
  have habs : ∀ w t, elimPadicNorm w t = ModularFormHeights.surjIffVal w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 rationalAux_7 hValueNeZero_35).1
  have hfin' : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (elimPadicNorm w rationalAux_7) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union hfin').subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (elimPadicNorm w rationalAux_7) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin hfin', (hPL.2.2 rationalAux_7 hValueNeZero_35).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have hvAux : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [hvAux]; exact hball ())
    have hElim : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => rationalAux_7) =
        C () () * rationalAux_7 := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hElim, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < elimPadicNorm w rationalAux_7 := by rw [habs]; exact (ModularFormHeights.surjIffVal w).pos hValueNeZero_35
    have hexpAux : Real.exp (-(Real.log (elimPadicNorm w rationalAux_7) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / elimPadicNorm w rationalAux_7 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, hexpAux, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp
/-- 证明给定的多项式取值界。 -/ private lemma logBound_52 (uniformPoints_4 : CharZeroDerivationCond_3) (hPL : ModularFormHeights.NumFieldPlaceCond) (hR : CharZeroGermCond)
    (htargetAux : PrimesCoeffCondCond) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (ha1Aux : 1 ≤ a) (hL0Aux : 𝒢.MidMask a X L 0)
    (hL1Aux : 𝒢.MidMask a X (L + 1 + dimA a 1) 2) (hU : 𝒢.NormalizedUnitProximity a X L f) (htargetAux_2 : 𝒢.LeadInlCarrier X L b)
    (htargetAux_3 : CharZeroDerivationRankGermData f₀ g₀ b) (hR0Aux : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (aevalAux_90 : ∀ x, aevalAux_2 (f ∘ I) γ (b x) = aevalAux_2 f₀ g₀ (b x)) (htrAux : RangeCond_8 R f γ)
    (hγ : ∀ i, 𝒢.CoeffEvalH X L (γ i) ∧ (elimPadicNorm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : CoeffCond_6 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : CoeffCond_6 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    elimPadicNorm w (ϑ * 𝒢.z.val (aevalAux_2 f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, elimPadicNorm w t = ModularFormHeights.surjIffVal w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.MidMask a X L 2 := sizeDim hL1Aux hALeL (by omega)
  have hbT : ∀ x j, 𝒢.CoeffEvalH X L (b x (𝒢.T j)) := htargetAux_2.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have rEqZero : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => isLocalMem (hfA l) (rEqZero l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (dimAux_15 hR hL2 (hU.2 l).1 (hbT x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have hDspan : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [derivationSmulApplyEq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hDker : ∀ e : Fin r ⊕ Fin c → ℚ, aevalAux_2 f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [aevalEq_352]
    exact Finset.sum_eq_zero fun x _ => by rw [aevalEq_355, htargetAux_3.kernel, mul_zero]
  have hInrNeNeZero : aevalAux_2 (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [aevalAux_90]; exact htargetAux_3.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hInrNeNeZero
  have hCardEq_25 : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := valuationNeZero hR hL0Aux (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => elimPadicNorm w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have hHtarget_3 : 0 < elimPadicNorm w (𝒢.z.val (γ l)) :=
    (show 0 < elimPadicNorm w (𝒢.z.val (γ i₁)) by rw [habs]; exact (ModularFormHeights.surjIffVal w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have hvl : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at hHtarget_3
    exact lt_irrefl _ hHtarget_3
  have realAux_103 : γ l ≠ 0 := fun h => hvl (by rw [h, valEqZero2])
  have hHtarget_6 : (γ l)⁻¹ ∈ 𝒢.z.A := isLocalMem (hCardEq_25 l) hvl
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have hCoeToNNRealEq_4 : ∀ i, 𝒢.CoeffEvalH X (L + 1 + dimA a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact polynomialEq_5 hR hsa (by omega) hX ha1Aux (sizedAux_2 hX1 le_rfl (by omega) (hγ i).1)
      (addDistinct hR hL0Aux (hγ l).1)
  have hMulMemEq : ∀ i, g' i ∈ 𝒢.z.A := fun i => (hCoeToNNRealEq_4 i).1
  have hHtarget_2 : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (dimAux_15 hR hL1Aux (hCoeToNNRealEq_4 i) fun j => sizedAux_2 hX1 le_rfl (by omega) (hbT x j)).1
  have hHtarget_5 : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [algMap2 (hCardEq_25 i) hHtarget_6, eqOrNeInvZeroEq (hCardEq_25 l) hHtarget_6]
  have hCastSuccEq : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (evalEvalEqMap e (fun x => b (.inl x)) fun x => hHtarget_2 _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (evalEvalEqMap e (fun x => b (.inl x)) fun x => hbf _ l).1
  have hspanA : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), aevalAux_2 (f ∘ I) γ d = aevalAux_2 f₀ g₀ d :=
    fun d hd => aevalEq_271 _ _ _ _ b aevalAux_90 hd
  have hkerAux : ∀ e : Fin r ⊕ Fin c → ℚ, aevalAux_2 (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [aevalEq_391, hspanA _ (hDspan e), hDker, mul_zero]
  have hkeyAux : aevalAux_2 f₀ g₀ ⁅D, D'⁆ = γ l * submodDerivation (f ∘ I) g' D D' := by
    rw [← uniformPoints_4 𝒢.K κ (f ∘ I) g' D D' (hkerAux _) (hkerAux _), aevalEq_391,
      hspanA _ (htargetAux_3.submodSpanAux_26 D (hDspan _) D' (hDspan _)), ← mul_assoc, mul_inv_cancel₀ realAux_103,
      one_mul]
  obtain ⟨hHtarget_7, hHtarget_8⟩ := submodDerivationEqSum (f ∘ I) g' D D' (hCastSuccEq _) (hCastSuccEq _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have hgleImpl : ∀ i, elimPadicNorm w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [hHtarget_5, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) hHtarget_3.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := aevalEqSum_7 (f ∘ I) g' _ hMulMemEq (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [hkerAux, valEqZero2] at this
    exact this.symm
  have hsvImpl : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(algebraMapEqSum Finset.univ fun i => (mulEq_727 (n i) (hMulMemEq i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (mulEq_727 (n i) (hMulMemEq i)).2
  have hHtarget : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [mulEq_773]
    rw [(algebraMapEqSum Finset.univ fun i => (mulEq_727 (n i) (hCastSuccEq e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (mulEq_727 (n i) (hCastSuccEq e i)).2
  have subgroupEquiv_26 : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases htrAux l n hn with h0 | ⟨l', hl'⟩
    · have h0Aux : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← hHtarget n e, h0Aux, map_zero, valEqZero2]
      · rw [← hHtarget n e', h0Aux, map_zero, valEqZero2]
    · have hWEqBy : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [hWEqBy, hsvImpl], by rw [hWEqBy, hHtarget],
        by rw [hWEqBy, hHtarget]⟩
  have hbbImpl := htargetAux ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) hR0Aux rEqZero hu hu' hgleImpl
    (hk e) (hk e') subgroupEquiv_26
  rw [hkeyAux, algMap2 (hCardEq_25 l) hHtarget_7, hHtarget_8, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ elimPadicNorm w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (ModularFormHeights.surjIffVal w).nonneg _
  have hn2 : 0 ≤ elimPadicNorm w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (ModularFormHeights.surjIffVal w).nonneg _
  cases w with
  | none =>
    have hValueNonneg_22 : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 hbbImpl hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log hValueNonneg_22]
  | some q =>
    refine (mul_le_mul h1 hbbImpl hn2 zero_le_one).trans ?_
    have hq1Aux : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases hqS : q ∈ S
    · simp only [hqS, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact hq1Aux
      · exact le_rfl
    · simp only [hqS, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q hqS) hc
/-- 证明给定的幂界。 -/ private lemma addLeFactorial (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (hkAux : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have hMonoEq_12 : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast hkAux
  have diffExp : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left diffExp (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have e3A : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have e4 : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, e3A, e4]
end LiftBoundCondCond_2
open LiftBoundCondCond_2 in
/-- 证明条件 LiftBoundCondCond_2。 -/ theorem hbasisApplyHlength : LiftBoundCondCond_2 := by
  intro uniformPoints_4 hPL encodeAux_10 hbasisApply hR hlength htargetAux 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S uniformPointsHbasisApply hU hU₀ hg₀ htargetAux_2
    coeFinsetProd_2 htargetAux_3 hValuePos_4 hR0Aux hCompAux_8 hClosedBallCons
  classical
  obtain ⟨hsa, hALeL, hX, -⟩ := id uniformPointsHbasisApply
  have hTopEqPosOfNeZero : aevalAux_2 f₀ g₀ (b (.inr ())) ≠ 0 := htargetAux_3.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTopEqPosOfNeZero
  have hκ : card κ ≤ a := hU₀.1
  have hLtOfLtOfLeEq_5 : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have ha1Aux : 1 ≤ a := by omega
  have hc1 : 1000 ≤ dimA a 1 := by simp only [dimA, pow_one]; omega
  have hc2Aux : dimA a 2 = dimA a 1 * dimA a 1 := by simp [dimA]; ring
  have hc4Impl : dimA a 4 = dimA a 1 * dimA a 1 * (dimA a 1 * dimA a 1) := by simp [dimA]; ring
  have hc0 : dimA a 0 = 1 := dimEqOne a
  have hInsertNotMem : ∀ M k, a ≤ M → M + dimA a k ≤ L + dimA a 4 → 𝒢.MidMask a X M k := fun M k ha hle =>
    sizeDim uniformPointsHbasisApply ha hle
  have hbig : dimA a 1 * dimA a 1 * 4 ≤ dimA a 1 * dimA a 1 * (dimA a 1 * dimA a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hDimEqLeMulOfPosLeft : dimA a 1 ≤ dimA a 1 * dimA a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + dimA a 2 + 4 * dimA a 1 with hN
  have hN2 : 𝒢.MidMask a X N 2 := hInsertNotMem N 2 (by omega) (by rw [hN, hc2Aux, hc4Impl]; nlinarith)
  have hInlInrDistinct : 𝒢.MidMask a X (N + dimA a 2) 0 :=
    hInsertNotMem _ 0 (by omega) (by rw [hN, hc0, hc2Aux, hc4Impl]; nlinarith)
  have inlInr : 𝒢.MidMask a X N 0 := hInsertNotMem _ 0 (by omega) (by rw [hN, hc0, hc2Aux, hc4Impl]; nlinarith)
  have hL2 : 𝒢.MidMask a X L 2 := hInsertNotMem L 2 hALeL (by rw [hc2Aux, hc4Impl]; nlinarith)
  have hL0Aux : 𝒢.MidMask a X L 0 := hInsertNotMem L 0 hALeL (by rw [hc0, hc4Impl]; nlinarith)
  have hL1Aux : 𝒢.MidMask a X (L + 1 + dimA a 1) 2 := hInsertNotMem _ 2 (by omega) (by rw [hc2Aux, hc4Impl]; nlinarith)
  have hbT : ∀ x j, 𝒢.CoeffEvalH X L (b x (𝒢.T j)) := htargetAux_2.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (dimAux_15 hR hL2 (hU.2 l).1 (hbT x)).1
  have hHtarget_4 : ∀ i, 𝒢.CoeffEvalH X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := coeFinsetProd_2.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.mvPIffEval (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.mvPIffEval (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.mvPIffEval (b ∘ .inr) f with hU₁
  have hrows : 𝒢.mvPIffEval b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.mvPIffEval (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have hInrEq_30 : 𝒢.CoeffEvalH X N (aevalAux_2 f₀ g₀ (b (.inr ()))) :=
    dimAeval hR hsa hALeL hX ha1Aux hκ hL2 hHtarget_4 hg₀ (hbT _)
  have hInrDistinct_6 : ϑ * 𝒢.z.val (aevalAux_2 f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero hValuePos_4 (valuationNeZero hR inlInr hInrEq_30 hTopEqPosOfNeZero)
  have hFromRowsEqBy : ComputableFactorialCond x (fromRows V W) U₁ Λ := by
    refine hfinSupport hPL x _ U₁ _ Λ hInrDistinct_6 ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (aevalAux_2 f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (aevalAux_2 f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [htargetAux_3.kernel, valEqZero2]
      · rfl
    rw [← hrows, ← hθ]
    exact hCompAux_8
  obtain ⟨FlipH, flipCond_12⟩ : ∃ FlipH : Matrix (Fin c) (Fin c) 𝒢.K,
      FlipH = Matrix.of fun i j => aevalAux_2 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have hFlipCondEq_3 : ∀ i j, 𝒢.CoeffEvalH X N (FlipH i j) := fun i j => by
    rw [flipCond_12, of_apply, uniformPoints_4 𝒢.K κ f₀ g₀ _ _ (htargetAux_3.kernel _) (htargetAux_3.kernel _)]
    exact dimSubmodDerivation hR hsa hALeL hX ha1Aux hκ hL2 hHtarget_4 hg₀ (hbT _) (hbT _)
  have hFlipCondEq_2 : ∀ i j, FlipH i j ∈ 𝒢.z.A := fun i j => (hFlipCondEq_3 i j).1
  have hDetEq_5 := ((hlength ℚ 𝒢 a X N hN2).2.1 (Fin c) FlipH (by simp only [Fintype.card_fin]; omega) hFlipCondEq_3).1
  have hDetDistinct_3 : 𝒢.z.val FlipH.det ≠ 0 := valuationNeZero hR hInlInrDistinct hDetEq_5 (by rw [flipCond_12]; exact htargetAux_3.matNeZero3)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (FlipH i j) :=
    ⟨_, rfl⟩
  have hMatrixEq_12 : B.det ≠ 0 := by
    have : B = ϑ • FlipH.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← LiftBoundCondCond_2.detEqMatrix FlipH hFlipCondEq_2]
    exact mul_ne_zero (pow_ne_zero _ hValuePos_4) hDetDistinct_3
  have periodPair : ∀ (isUnitComap : Fin r → ℚ) (y : Fin c → ℚ),
      isUnitComap ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim isUnitComap y x • b (.inl x)) (f l)) := by
    intro isUnitComap y
    funext l
    rw [(evalEvalEqMap (Sum.elim isUnitComap y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.mvPIffEval, vecMul, dotProduct, Fintype.sum_sum_type]
  have hMvPolyEqIsomorphic : ∀ (isUnitComap toExtAux_23 : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (aevalAux_2 f₀ g₀
        ⁅∑ x, Sum.elim isUnitComap y x • b (.inl x), ∑ x, Sum.elim toExtAux_23 y' x • b (.inl x)⁆) := by
    intro isUnitComap toExtAux_23 y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * FlipH i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * FlipH i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (FlipH i j)) := fun i => by
      obtain ⟨hm, hvAux⟩ := LiftBoundCondCond_2.algebraMapEqSum Finset.univ fun j =>
        (LiftBoundCondCond_2.mulEq_741 (y i) (LiftBoundCondCond_2.mulEq_741 (y' j) (hFlipCondEq_2 i j)).1).1
      refine ⟨hm, hvAux.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(LiftBoundCondCond_2.mulEq_741 _ (LiftBoundCondCond_2.mulEq_741 (y' j) (hFlipCondEq_2 i j)).1).2,
        (LiftBoundCondCond_2.mulEq_741 _ (hFlipCondEq_2 i j)).2]
    have hM : ∀ i j, FlipH i j = aevalAux_2 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [flipCond_12, of_apply]
    rw [aevalEq_354 f₀ g₀ b htargetAux_3.radical]
    simp only [← hM]
    rw [(LiftBoundCondCond_2.algebraMapEqSum Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set coeffEqSign : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with elimLog_3
  have hSupportEq_24 : (Function.support (coeffEqSign ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [elimLog_3, h'])
  have hbfin : (Function.support coeffEqSign).Finite := by
    refine ((hSupportEq_24.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have hHasSumUniv : ∑ᶠ w, coeffEqSign w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option hSupportEq_24, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [elimLog_3, h'])]
    simp only [elimLog_3, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (isUnitComap toExtAux_23 : Fin r → ℚ) (y y' : Fin c → ℚ), CoeffCond_6 w 1 x (isUnitComap ᵥ* V + y ᵥ* W) →
      CoeffCond_6 w 1 x (toExtAux_23 ᵥ* V + y' ᵥ* W) → elimPadicNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (coeffEqSign w) := by
    intro w isUnitComap toExtAux_23 y y' hu hu'
    obtain ⟨I, γ, aevalAux_90, htrAux, hγ⟩ := hClosedBallCons w
    rw [periodPair] at hu hu'
    rw [hMvPolyEqIsomorphic isUnitComap toExtAux_23 y y']
    exact logBound_52 uniformPoints_4 hPL hR htargetAux hsa hALeL hX ha1Aux hL0Aux hL1Aux hU htargetAux_2 htargetAux_3 hR0Aux w I γ aevalAux_90 htrAux hγ _ _
      hu hu'
  have hHbasisApplyEq_2 := hbasisApply ι (Fin r) (Fin c) x V W B coeffEqSign hMatrixEq_12 hbfin hbound
  have haddAux := encodeAux_10 ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact coeFinsetProd_2) hFromRowsEqBy hHbasisApplyEq_2
  rw [htarget]
  refine LiftBoundCondCond_2.germAux_3 haddAux ?_
  rw [hHasSumUniv]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact addLeFactorial a r c (card κ) Λ _ hκ hLtOfLtOfLeEq_5 hcard
end Arithmetic.V.SharpForm
end
end

/- P.M81472 -/
section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.RationalAbc Arithmetic.V.SubIffFam Arithmetic.Variants.TowerComparisons
/-- 证明条件 DualDualCondExpansionData。 -/ theorem loc2 : DualDualCondExpansionData :=
  have s := UniformEffectiveAlgebra.bGtHeight arithmeticAux_17
  { maximalEqLog := ModularFormHeights.haveIPrime
    short := ModularFormHeights.transferLattice ModularFormHeights.arithmeticAux_104 ModularFormHeights.primesPrime
    bracket := ModularFormHeights.aevalEqMapZero
    matrixCard := ModularFormHeights.bracketHsurj ModularFormHeights.aevalEqMapZero
    mulEq_31 := DerivationCharZeroTheory.dualCond
    ext := DerivationCharZeroTheory.intermediateFieldAdjoin
    closure := SpaceAt.formallyEtaleAlgClosure
    lift := EffectiveLogDerivatives.TopologicalSpaceENNRealCond.hdownHliftIdealSpan
    cut := EffectiveLogDerivatives.TopologicalSpaceENNRealCond.hxEval
    arithmeticAux := arithmeticAux_17
    parameters := fun a => parametersBGt s a 0
    factor := fun a => s.factor a _ _ (bGtPowLePowRight (i := 1) (j := 2) s.bGt) (bGtSuccPos s a s.root 0)
      (bGtSuccPos s a s.height 0)
    smLeSum := One.integerSimpleLeRfl }
end Arithmetic.V.SharpForm
end

/- P.M59587 -/
section
namespace Arithmetic.V.SharpForm
/-- 由 denNum 推出 BallEtaleSizedIteratesData。 -/ theorem hGGIndepHspanHsize : BallEtaleSizedIteratesData :=
  denNum loc2
    ⟨vecMulDiagonalMulOneDiv, existsMaxImageUniv_2, bGt_5, hGHo, hboundCard, shortPrimes, evalReflect_2, primesPadicValRat⟩
    ⟨hcastMvPoly, sizedDim, basisMemSized, expBoundGerm, hcardDimBound, linearIndependentIff_2, dimSize,
      basisHBdef, hcardPoint, valDual_2, zeroLeLeRfl, linearIndependentSizeDim⟩
    ⟨hyUnfoldInl, hcardAux, arithmeticCond_47, pushNotAux_15, isFractionRingInjective, goodCardEqZero, hcardLog,
      rangePiFinset, openImmersionRestriction, algebraMapHy, prodEq_37, singleAux_13, mvPolyAeval_31, keyMvPoly_4,
      mvPolyOptionEquivLeft_2, hcardAddBound, charZeroAlgClosure, hfindHbasisHbasisUnfold⟩
    ⟨existsMaxImageUniv_5, uniformPointsCard, dimDimBound_2, cardEqZeroOrPos, arithmeticAux_200,
      submodSpanAux_19, hcommHball, dimDimBound, haHcomm, uniformPointsHcard⟩
    ⟨liftCond_23, hbasisInrDsimp, ballHu, hbasisApplyHlength, keyMatrix_4, uniformPointsHlength,
      unfoldABound, liftCond_47, absurdNotLtZero, arithmeticAux_160⟩
end Arithmetic.V.SharpForm
end

/- P.M13635 -/
section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.Variants.TowerComparisons
/-- 证明条件 NumFieldFinrankCond_216。 -/ theorem rankHstepHadmissible (a : ℕ) : NumFieldFinrankCond_216 a (arithmeticAux a)^[9 ^ 5] :=
  have rank := PolynomialElimination.boundedDegreeMvPoly_14
    (PolynomialElimination.hlocNoethHzero PolynomialElimination.existsEquivFinRange PolynomialElimination.systemAux)
  have explicitConstantsForm := arithmeticVariants_11 a _ _ (bGtPowLePowRight (i := 0) (j := 4) arithmeticAux_17)
  hstepHadmissible arithmeticAux_17 (PolynomialElimination.oneBoundBddDegree rank) (SubEqCases.PolynomialElimination.arithmeticLiftCond rank) a _ _
    (bGtPowLePowRight (i := 4) (j := 5) arithmeticAux_17)
    (arithmeticVariants_14 (DerivationCharZeroTheory.dualLoc DerivationCharZeroTheory.mvPolyAeval DerivationCharZeroTheory.hunitNotLt DerivationCharZeroTheory.finIffFg
      DerivationCharZeroTheory.injectiveAeval) DerivationCharZeroTheory.mvPolyAeval DerivationCharZeroTheory.intermediateFieldAdjoin a _ _ (bGtPowLePowRight (i := 1) arithmeticAux_17)
      (hstepDen PolynomialElimination.existsEquivFinRange CardAbs.mvPolyAeval_7 a _ _ (bGtPowLePowRight (i := 0) arithmeticAux_17)))
    explicitConstantsForm.1 explicitConstantsForm.2
/-- 证明条件 NumFieldMvPolyCond_6。 -/ theorem parametersReg : NumFieldMvPolyCond_6 :=
  have parameters := sizeSizeBound hGGIndepHspanHsize.reg
  hcardCard_2 arithmeticAux_17 hGGIndepHspanHsize.reg (fEqHstrict hGGIndepHspanHsize.reg hGGIndepHspanHsize.extension hGGIndepHspanHsize.above)
    (hbasicAlgIndependent arithmeticAux_17 (generatorBGt (UniformEffectiveAlgebra.bGtHeight arithmeticAux_17)) hGGIndepHspanHsize.reg hGGIndepHspanHsize.dependent parameters)
    (hcoordRegularEq SubEqCases.hWKey hGGIndepHspanHsize.reg hGGIndepHspanHsize.linear parameters) cardElim_3 rankHstepHadmissible
    (hzHspan expOneLeExp_2 unfoldFinrank_3 phaseAux_7) dsimpCoord
end Arithmetic.V.SharpForm
end

/- P.M80866 -/
section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.Variants Arithmetic.Variants.TowerComparisons
/-- 证明条件 BddParametersOneExtensionData。 -/ theorem boundedParameters : BddParametersOneExtensionData :=
  have s := UniformEffectiveAlgebra.bGtHeight arithmeticAux_17
  { arithmeticAux_17 := arithmeticAux_17
    bounded := boundedDegree_2
    parameters := loc2.parameters
    maximalEqLog := RationalAbc.mvMat.finitePlace_2
    mvPIffEval := One.hrowsMatrix
    minpoly := EffectiveLogDerivatives.mvMat.isIntegralIsIntegral
    infinitePlaceMult := CharZeroH.finitePlaceUniv
    quot := s.height
    tangent := TowerComparisons.PrimeCharPCond.hcardAeval_2
    root := s.root }
open Arithmetic.IsComplete
/-- 证明条件 DualErrCondExtensionData。 -/ theorem basisAdjoinRange : DualErrCondExtensionData :=
  have basis := adjoinRange_2 rangeFromSpec
  { maximalEqLog := normEqNormNonneg
    dual := dimAux_8 smoothExistsIsStandardSmoothOf finiteOfRankEqNatFinrank DerivationCharZeroTheory.mvPolyAeval
    errCond := fun h => h hOScheme smoothExistsIsStandardSmoothOf exteriorPowerAlternatingMapLinear
      (regAt_5 isAffineOpenGermToFunctionField basis matrixDet_11)
      (unfoldIntermediateField_2 (hflatHassoc tupleSort trivSqZeroExtResidualByPow adicCompletionAux
        codRestrictToSubring maximalIdealIdeal) isAffineOpenGermToFunctionField basis smoothOfRelativeDimensionExistsIs_2
        smoothExistsIsStandardSmoothOf matrixDet_11) }
/-- 证明 NumFieldClosedsCond 等条件。 -/ theorem atlasAdjoinRange (h : ArithCond_137) : NumFieldClosedsCond ∧ NumFieldClosedsCond_3 ∧ NumFieldClosedsCond_2 := by
  have atlas := hprimHcoord existsPrimitiveElementOneNeZero constantsToAlgebra rangeFromSpec
    (adjoinRange_2 rangeFromSpec)
  have poly := adjoinInductionMem normEqNormNonneg
  have of := formHeightAux_3 normEqNormNonneg atlas
    (isAlgIsAlgDef (finiteDimensionalIntermediateField ofFiniteIsAlg valuationSubringVal_2) atlas basisAdjoinRange.dual
      hOScheme) basisAdjoinRange.dual smoothExistsIsStandardSmoothOf exteriorPowerAlternatingMapLinear poly
    (swapAbsurd normEqNormNonneg poly basicOpenExistsBasicOpenLe) supportEq_8 _ h.2
  have pr := arithmeticAux_155 normEqNormNonneg (valueHN normEqNormNonneg) supportEq_8
    (placeProdPos normEqNormNonneg)
  have firstProj := (of _).1 h.1
  exact ⟨firstProj, pr.1 firstProj⟩
end Arithmetic.V.SharpForm
end

/- P.M18308 -/
section
namespace Arithmetic.V.SharpForm
open Arithmetic.IsComplete (NumFieldClosedsCond NumFieldClosedsCond_3 NumFieldClosedsCond_2)
/-- 合并正则参数、坐标规模及基变换的估计。 -/ theorem parametersRegUnfoldHJdef : ComplementOneCondOneCond :=
  ⟨parametersReg, hcompHspan, numDen_6, equivOfBijective_5,
    oneCond, oneCond_2, hcoordSizeDim, injectiveBasisHsurjInjective, langCond_11, unfoldHJdef, subringLogMax, sqrtBound_22,
    dsimpFinrank, logHcard, unfoldLeSelfPow⟩
/-- 汇集各个位的误差估计和增长界。 -/ theorem adjoinRange_14 : HlengthErrErrCondAdjoinRange :=
  ⟨hlengthErr, adjoinRange_3, hcardToFinset, langCond_9, langCond_5, langCond_6, langCond_7,
    placeNorm, arithmeticPointIff, errCond_2, errCond_3, hsizeIndependent, hbalancedTower⟩
/-- 把参数规模界传给显式高度不等式。 -/ theorem towerCond_5 : TowerCond_5 := towerCond_2 hGGIndepHspanHsize boundedParameters parametersRegUnfoldHJdef
/-- 将标架的秩条件与参数估计合并，给出后续使用的幂塔界。 -/ theorem towerCond : TowerCond := rankFrames hGGIndepHspanHsize boundedParameters parametersRegUnfoldHJdef
/-- 取正则化转移的第一项结论。 -/ theorem adjoinRange_8 : ArithCond_32 := (transferReg hGGIndepHspanHsize boundedParameters basisAdjoinRange adjoinRange_14 towerCond_5).1
/-- 取正则化转移的第二项结论。 -/ theorem adjoinRange : ArithCond_137 := (transferReg hGGIndepHspanHsize boundedParameters basisAdjoinRange adjoinRange_14 towerCond_5).2
/-- 将局部坐标图的结论合并为闭集条件。 -/ theorem adjoinRange_6 : NumFieldClosedsCond ∧ NumFieldClosedsCond_3 ∧ NumFieldClosedsCond_2 := atlasAdjoinRange adjoinRange
end Arithmetic.V.SharpForm
end

/- P.M11123 -/
section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Arithmetic.V.EffectiveForm AbcStatement
/-- 把显式高度不等式用于给定的多项式，再代入坐标减一，保留五层幂塔常数。 -/ theorem unitProximityExplicit : UnitProximityBound fun g => tower 5 (10 ^ 8 * (g + 1) ^ 3) :=
  boundedDegreeMvPoly_36 boundedDegree_2 _ (Corollaries.LaplacianWNonnegTheory.sizesFrames boundedDegree_2 _ Arithmetic.V.SharpForm.towerCond.1)
end Corollaries.SumProduct.ExplicitConstantsForm
end

/- P.M05309 -/
section
namespace Corollaries.SumProduct.ExplicitConstantsForm
/-- 在生成子域上应用五层幂塔界，用生成元的高度吸收判别式项。 -/ theorem unitHeightEstimate : NormalizedUnitProximity fun g => AbcStatement.tower 5 (10 ^ 8 * (g + 1) ^ 3) := normalizeDiscriminant generatedFieldDiscriminant _ unitProximityExplicit
/-- 将条件熵给出的聚集下界与高度不等式给出的排除结论合并。 -/ theorem sumProductAndManyTerms : ThreeSets ∧ ManyTerms :=
  combineEstimates (extractCluster entropyDecay uniformSpread quotientEntropyBound valuationSpread valuationConcentration) towerComparisons
    manyFoldTransfer (excludeCluster boundedHeightCount exceptionalCount _ unitHeightEstimate)
/-- 取第一分量，得到数域上三集合的严格和积二择一。 -/ theorem threeSets : ThreeSets := sumProductAndManyTerms.1
/-- 取第二分量，得到同一集合的多重和与多重积的基数界。 -/ theorem manyTerms : ManyTerms := sumProductAndManyTerms.2
end Corollaries.SumProduct.ExplicitConstantsForm
end

end
