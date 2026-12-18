import Conjectures.Goldbach.AlreadSectorSlope.SectorChart

/-!
# 权重比较、良序下降和临界参数

横纵指数 i、j 的整数权为 ni+kj，对应比例 u ≈ v^(n/k)。
低斜率面与高斜率面的最大权比较给出横指数次序。换元时以最小横指数为首项、
扇带指数为次项构造字典序。最后利用代数次数和重数把不满足严格估计的参数缩至有限类型。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 以正整数权重 n、k 加权横纵指数。 -/
def weight (n k : ℕ) (e : Fin 2 →₀ ℕ) : ℕ := n * e 0 + k * e 1

/-- 指数属于支撑且在给定权重下达到最大值。 -/
def Active (P : Poly) (n k : ℕ) (e : Fin 2 →₀ ℕ) : Prop :=
  e ∈ P.support ∧ ∀ j ∈ P.support, weight n k j ≤ weight n k e

/-- 低斜率面的每个横指数都不大于高斜率面的任一横指数。 -/
theorem horizontal_bound {P : Poly} {n k r : ℕ} {e a : Fin 2 →₀ ℕ}
    (hlt : n < k*r) (he : Active P n k e) (ha : Active P r 1 a) :
    e 0 ≤ a 0 := by
  -- 分别把两个指数代入对方的最大权不等式，消去纵指数差。
  have h₁ := he.2 a ha.1
  have h₂ := Nat.mul_le_mul_left k (ha.2 e he.1)
  unfold weight at h₁ h₂
  by_contra! bad
  nlinarith [Nat.mul_lt_mul_of_pos_right hlt (Nat.sub_pos_of_lt bad),
    Nat.mul_sub_left_distrib (k*r) (e 0) (a 0),
    Nat.mul_sub_left_distrib n (e 0) (a 0)]

/-- 整数幂换元后，若首项未严格减小，次项 n 也严格小于旧扇带指数 r。 -/
theorem integral_drop {P : Poly} {n r m : ℕ} {e a : Fin 2 →₀ ℕ}
    (hlt : n < r) (he : Active P n 1 e) (ha : Active P r 1 a)
    (hm : m ≤ e 0) : Prod.Lex (· < ·) (· < ·) (m,n) (a 0,r) := by
  have le := hm.trans (horizontal_bound (by simpa using hlt : n < 1*r) he ha)
  rcases le.eq_or_lt with h|h
  · rw [h]
    exact Prod.Lex.right _ hlt
  · exact Prod.Lex.left _ _ h

/-- 倒数幂换元时，k 倍新首项不超过旧横指数，故新首项严格下降。 -/
theorem reciprocal_drop {P : Poly} {k r m : ℕ} {e a : Fin 2 →₀ ℕ}
    (hlt : 1 < k*r) (he : Active P 1 k e) (ha : Active P r 1 a)
    (hk : 1 < k) (hm : 0 < m) (heq : k*m ≤ e 0) :
    Prod.Lex (· < ·) (· < ·) (m,k) (a 0,r) := by
  have le := heq.trans (horizontal_bound hlt he ha)
  have lt : m < k*m := by simpa using Nat.mul_lt_mul_of_pos_right hk hm
  exact Prod.Lex.left _ _ (lt.trans_le le)

/-- 对既约斜率归一化后的算术数据分类。严格阈值之外仅余低权单根、特定二重根和斜率一的两类。 -/
theorem critical_weights (n k m i j D e M : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hr : n = 1 ∨ n < k)
    (hm : 0 < m) (he : 0 < e) (hnr : n = 1 → 2 ≤ e)
    (hmD : m*e ≤ D) (hM : M = k*(n*D+j)+n*i) :
    n + (n+k)*m < M ∨
    (M = 2*k ∧ m = 1) ∨
    (n = 2 ∧ k = 3 ∧ M = 12 ∧ m = 2) ∨
    (n = 1 ∧ k = 1 ∧ M = 2*m+1 ∧ e ≤ 3) ∨
    (n = 1 ∧ k = 1 ∧ M = 2*m ∧ e = 2) := by
  -- 由压缩面次数 D 至少为重数 m 乘代数次数 e，先得到 M ≥ knm。
  have hD : m ≤ D := le_trans (by simpa using Nat.mul_le_mul_left m he) hmD
  have hL : k*(n*D) ≤ M := hM ▸ by
    exact le_trans (Nat.mul_le_mul_left k (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hB := (Nat.mul_le_mul_left k (Nat.mul_le_mul_left n hD)).trans hL
  -- 以下只需处理严格阈值失败的情形。
  by_cases ok : n+(n+k)*m < M
  · exact Or.inl ok
  have bad := le_of_not_gt ok
  -- 当 n = 1 时，非有理换元分支保证 e 至少为二。
  by_cases h₁ : n = 1
  · subst n
    have he₂ := hnr rfl
    have h₂ := (Nat.mul_le_mul_left k ((Nat.mul_le_mul_left m he₂).trans hmD))
    simp only [one_mul] at hL
    have lo := h₂.trans hL
    -- 若 k 也为一，用 2m ≤ M ≤ 2m+1 逐一控制 e。
    by_cases h₃ : k = 1
    · subst k
      simp only [one_mul] at hL lo
      have e₃ : e ≤ 3 := by
        by_contra! h
        have := Nat.mul_le_mul_left m h
        omega
      by_cases eq : M = 2*m+1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,eq,e₃⟩)))
      have e₂ : e = 2 := by
        by_contra! h
        have := Nat.mul_le_mul_left m (show 3 ≤ e by omega)
        omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,by omega,e₂⟩)))
    -- 若 k 至少为二，则 km ≤ m+1 迫使 m = 1。
    have k₂ : 2 ≤ k := by omega
    have km : k*m ≤ m+1 := by nlinarith
    have m₁ : m = 1 := by
      have := Nat.mul_le_mul_right m k₂
      omega
    subst m
    exact Or.inr (Or.inl ⟨by omega,rfl⟩)
  -- 当 n 不等于一时，n < k。假设 n 至少为三会与权重上界矛盾。
  have hnk : n < k := hr.resolve_left h₁
  have n₂ : n = 2 := by
    by_contra! h
    have n₃ : 3 ≤ n := by omega
    have b₃ := (Nat.mul_le_mul_left k (Nat.mul_le_mul_right m n₃)).trans hB
    have lt := Nat.mul_lt_mul_of_pos_right hnk hm
    have le : k ≤ k*m := by simpa using Nat.mul_le_mul_left k hm
    nlinarith
  subst n
  -- 剩下 n = 2 时有 k ≥ 3，代回后只需考察 m = 1 或 m = 2。
  have k₃ : 3 ≤ k := by omega
  have km : k*m ≤ 2*m+2 := by nlinarith
  have three := Nat.mul_le_mul_right m k₃
  have m₂ : m = 1 ∨ m = 2 := by omega
  rcases m₂ with rfl|rfl
  · have k₄ : k = 3 ∨ k = 4 := by omega
    rcases k₄ with rfl|rfl
    · exact Or.inr (Or.inl ⟨by omega,rfl⟩)
    · exact Or.inr (Or.inl ⟨by omega,rfl⟩)
  -- 二重根情形进一步强制 k = 3、M = 12。
  · have ke : k = 3 := by omega
    subst k
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega,rfl⟩))

end Conjectures.Goldbach.SectorPacking.Newton
