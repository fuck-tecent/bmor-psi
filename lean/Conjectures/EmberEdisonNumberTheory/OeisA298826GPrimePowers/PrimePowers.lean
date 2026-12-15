import Conjectures.EmberEdisonNumberTheory.OeisA298826DirichletConvolution.Convolution

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution

open Finset Nat

private theorem G_prime_pow_eq_sum_antidiagonal {p : ℕ} (hp : p.Prime) (e : ℕ) :
    G (p ^ e) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal e,
        ArithmeticFunction.moebius (p ^ ij.1) * ArithmeticFunction.moebius (p ^ ij.2) *
          twinWeight ((p ^ ij.1).gcd (p ^ ij.2)) := by
  rw [G_apply]
  symm
  apply sum_nbij fun ij : ℕ × ℕ => (p ^ ij.1, p ^ ij.2)
  · intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [mem_divisorsAntidiagonal]
    exact ⟨by rw [← pow_add, hij], pow_ne_zero e hp.ne_zero⟩
  · simp only [Set.InjOn, mem_coe]
    intro x _ y _ hmap
    exact Prod.ext (Nat.pow_right_injective hp.two_le (congrArg Prod.fst hmap))
      (Nat.pow_right_injective hp.two_le (congrArg Prod.snd hmap))
  · simp only [Set.SurjOn, Set.subset_def, mem_coe, mem_divisorsAntidiagonal, Set.mem_image]
    rintro ⟨x, y⟩ hxy
    have hx : x ∣ p ^ e := by
      rw [← hxy.1]
      exact Nat.dvd_mul_right x y
    have hy : y ∣ p ^ e := by
      rw [← hxy.1]
      exact Nat.dvd_mul_left y x
    rcases (Nat.dvd_prime_pow hp).mp hx with ⟨i, _, rfl⟩
    rcases (Nat.dvd_prime_pow hp).mp hy with ⟨j, _, rfl⟩
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    apply Nat.pow_right_injective hp.two_le
    change p ^ (i + j) = p ^ e
    rw [pow_add, hxy.1]
  · intro ij _
    rfl

theorem G_prime_pow_zero (p : ℕ) : G (p ^ 0) = 1 := by
  simp [G_apply, twinWeight]

theorem G_prime_pow_one {p : ℕ} (hp : p.Prime) : G (p ^ 1) = -2 := by
  rw [G_prime_pow_eq_sum_antidiagonal hp 1]
  have hantidiagonal : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  rw [hantidiagonal]
  simp [twinWeight, ArithmeticFunction.moebius_apply_prime hp]

theorem G_prime_pow_two {p : ℕ} (hp : p.Prime) : G (p ^ 2) = twinWeight p := by
  rw [G_prime_pow_eq_sum_antidiagonal hp 2]
  have hantidiagonal : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by
    ext ⟨i, j⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  rw [hantidiagonal]
  have hmoebius : ArithmeticFunction.moebius (p ^ 2) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by decide)]
    simp
  simp [ArithmeticFunction.moebius_apply_prime hp, hmoebius]

theorem G_prime_pow_two_of_eq_two {p : ℕ} (hp : p.Prime) (h : p = 2) :
    G (p ^ 2) = 2 := by
  subst p
  rw [G_prime_pow_two hp]
  simp [twinWeight]

theorem G_prime_pow_two_of_ne_two {p : ℕ} (hp : p.Prime) (h : p ≠ 2) :
    G (p ^ 2) = 0 := by
  rw [G_prime_pow_two hp]
  unfold twinWeight
  have hnot : ¬ p ∣ 2 := by
    intro hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
    · exact hp.ne_one rfl
    · exact h rfl
  simp [hnot]

theorem G_prime_pow_eq_zero_of_ge_three {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    G (p ^ e) = 0 := by
  rw [G_prime_pow_eq_sum_antidiagonal hp e]
  apply sum_eq_zero
  rintro ⟨i, j⟩ hij
  have hsum : i + j = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : i ≤ 1
  · have hj : 2 ≤ j := by omega
    have hmoebius : ArithmeticFunction.moebius (p ^ j) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp [show j ≠ 1 by omega]
    simp [hmoebius]
  · have hmoebius : ArithmeticFunction.moebius (p ^ i) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp [show i ≠ 1 by omega]
    simp [hmoebius]

theorem G_apply_prime_pow {p e : ℕ} (hp : p.Prime) :
    G (p ^ e) = if e = 0 then 1 else if e = 1 then -2 else if e = 2 ∧ p = 2 then 2 else 0 := by
  by_cases he0 : e = 0
  · subst e
    rw [G_prime_pow_zero]
    simp
  by_cases he1 : e = 1
  · subst e
    rw [G_prime_pow_one hp]
    simp
  by_cases he2 : e = 2
  · subst e
    by_cases hp2 : p = 2
    · rw [G_prime_pow_two_of_eq_two hp hp2]
      simp [hp2]
    · rw [G_prime_pow_two_of_ne_two hp hp2]
      simp [hp2]
  have he3 : 3 ≤ e := by omega
  rw [G_prime_pow_eq_zero_of_ge_three hp he3]
  simp [he0, he1, he2]

end Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution
