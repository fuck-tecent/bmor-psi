import Conjectures.Goldbach.FctCube25.PData

/-!
# P 图的局部收益求和

四个参数满足乘积公式，可以逐素数求和。只在整除立方底数的素数处计算，
此时分母的赋值为零，常数 64 只会增加收益。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- 乘积不为零时，各个因子的赋值之和就是积的赋值。取负不改变赋值。 -/
private lemma product_value (p : Nat.Primes) (t : Fin 4 → PadicAlgCl p.val)
    (s : Finset (Fin 4)) (hne : (∏ i ∈ s, (1 - (t i)^2)) ≠ 0) :
    VExact p.val (∏ i ∈ s, (1 - (t i)^2)) (∑ i ∈ s, padVal ((t i)^2 - 1)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact VExact.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hne ⊢
    rw [Finset.sum_insert hi]
    obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.mp hne
    have hn : (t i)^2 - 1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hne₁).symm
    have hv := (vExact_padVal hn).neg
    rw [neg_sub] at hv
    exact hv.mul (ih hne₂)

/-- 四根总收益至少为立方底数在该素数处阶数的三倍。 -/
theorem sum_credit {x y z : ℤ} (h : Core x y z) (p : Nat.Primes)
    (t : Fin 4 → PadicAlgCl p.val)
    (he : (∏ i, (1 - (t i)^2)) = 64 * (y : PadicAlgCl p.val)^3 /
      (z : PadicAlgCl p.val)^25) :
    3 * (y.natAbs.factorization p.val : ℝ) ≤ ∑ i, credit y p (t i) := by
  by_cases hp : p.val ∣ y.natAbs
  · obtain ⟨_, hy, hz, _, _, hyz, _⟩ := h
    -- 分母与 y 互素，因此 z 的赋值恰为零。
    have hpz : ¬ p.val ∣ z.natAbs := by
      intro hd
      exact p.property.not_dvd_one (hyz.gcd_eq_one ▸ Nat.dvd_gcd hp hd)
    have hY := (DegreeSix.int_exact p (X := y) rfl (Nat.zero_lt_of_lt hy)).val
    have hZ := (DegreeSix.int_exact p (X := z) rfl (Nat.zero_lt_of_lt hz)).val
    rw [Nat.factorization_eq_zero_of_not_dvd hpz, Nat.cast_zero] at hZ
    have h64 : VExact p.val (64 : PadicAlgCl p.val) (multiplicity p.val 64 : ℝ) := by
      simpa only [Nat.cast_ofNat] using
        (VExact.natCast (p := p.val) (n := 64) (by decide))
    -- 同一个非零乘积的赋值唯一。舍弃 64 的非负贡献。
    have hv := (h64.mul (hY.pow 3)).div (hZ.pow 25)
    rw [← he] at hv
    have hv' := (product_value p t Finset.univ hv.ne).unique hv
    simp only [credit, ite_eq_left hp]
    rw [hv', Nat.cast_ofNat, mul_zero, sub_zero]
    exact le_add_of_nonneg_left (by positivity)
  · simp [credit, hp, Nat.factorization_eq_zero_of_not_dvd hp]

end CubeTwentyFive.Price

end
