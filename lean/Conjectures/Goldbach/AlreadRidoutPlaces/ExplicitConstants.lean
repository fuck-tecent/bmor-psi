import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.RationalRadicalInequality
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 将各辅助尺度归入同一幂塔上界，固定可计算的常数。 -/

/- P.M45407 → P.AbcPolynomialMethod.TowerConstants.LamIdentityMulComm
   直接导入 P.M04963、P.M06157、P.M74499。-/
section
namespace Arithmetic.AbcPoly
open E modularCard
section BinaryPowerBounds
variable {x y a b : ℕ}
/-- 将两个以二为底的幂界相乘，指数随之相加。 原名 w439130.w873140.v908994。-/
private theorem mulTwoPowerBounds (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
/-- 对以二为底的幂界取幂，原指数乘以幂次。 原名 w439130.w873140.v315885。-/
private theorem powTwoPowerBound (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
/-- 增大以二为底的指数可放宽上界。 原名 w439130.w873140.w968797。-/
private theorem raiseTwoPowerBound (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
/-- 相加两个以二为底的幂界时，较大指数加一即可。 原名 w439130.w873140.v637389。-/
private theorem addTwoPowerBounds (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := raiseTwoPowerBound h' hab
  rw [pow_succ]
  omega
/-- 自然数加一后，其以二为底的幂界指数至多增加一。 原名 w439130.w873140.v330263。-/
private theorem succTwoPowerBound (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := addTwoPowerBounds h (b := 0) le_rfl (Nat.zero_le a)
end BinaryPowerBounds
/-- 利用自然数小于二的自身次幂给出弱上界。 原名 w439130.w873140.w660243。-/
private theorem selfTwoPowerBound (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
set_option maxHeartbeats 950000 in
/-- 汇总各层幂界，给出统一消失判据规模的二进制指数上界。 原名 w439130.w873140.w915111。-/
theorem towerBinaryBound {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    towerSz ar7 a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [towerSz, RationalAbc.ar16, towerSz3, constConst2, RationalAbc.towerSz2]
  -- 把阶段数与标签数的乘积记为 c，先把 c 统一控制在二次幂之内。
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have nlA : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have hUNotMemP : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have frameInProof_7 := powTwoPowerBound hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    raiseTwoPowerBound (addTwoPowerBounds (mulTwoPowerBounds (show 2 ≤ 2 ^ 1 by norm_num) (mulTwoPowerBounds (show 1000 ≤ 2 ^ 10 by norm_num) frameInProof_7))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact raiseTwoPowerBound (powTwoPowerBound hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : ar27 s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    raiseTwoPowerBound (powTwoPowerBound hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have submoduleInProof_24 : 0 < P ^ 7 * n ^ 2 := by positivity
  -- 把两层对数所需的界改写成二的幂。后面用相同底数比较各因子。
  have hD : logLog c n (ar27 s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := mulTwoPowerBounds (c₁.trans (mulTwoPowerBounds (le_refl (2 ^ 20)) (powTwoPowerBound (selfTwoPowerBound P) 5))) nlA
    have hd : sqrtLog (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (powLeAdd6 (mulTwoPowerBounds (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) nlA).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := raiseTwoPowerBound (b := 2 ^ 28 * (P * n * P)) (mulTwoPowerBounds (mulTwoPowerBounds (mulTwoPowerBounds (mulTwoPowerBounds (show 128 ≤ 2 ^ 7 by norm_num)
      (powTwoPowerBound nlA 3)) (hd.trans (selfTwoPowerBound _))) (powTwoPowerBound hb 4)) (powTwoPowerBound hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact raiseTwoPowerBound (mulTwoPowerBounds (mulTwoPowerBounds (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (powTwoPowerBound h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize logLog c n (ar27 s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := raiseTwoPowerBound (b := 2 ^ 62 * W) (mulTwoPowerBounds (powTwoPowerBound (mulTwoPowerBounds (show 100 ≤ 2 ^ 7 by norm_num)
    (powTwoPowerBound (mulTwoPowerBounds (succTwoPowerBound hR) (powTwoPowerBound hD 2)) 3)) 200) (powTwoPowerBound (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : ar7 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    raiseTwoPowerBound (powTwoPowerBound hQ _) ((Nat.mul_le_mul_left _ (maxLePow2 hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact raiseTwoPowerBound (powTwoPowerBound (mulTwoPowerBounds (mulTwoPowerBounds (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) frameInProof_7) (succTwoPowerBound (mulTwoPowerBounds (succTwoPowerBound hL) hR))) 2)
    (by omega)
end Arithmetic.AbcPoly
end
