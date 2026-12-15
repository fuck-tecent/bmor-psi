import Conjectures.EmberEdisonNumberTheory.OeisA298826GPrimePowers.PrimePowers
import Conjectures.EmberEdisonNumberTheory.OeisA298826Multiplicativity.Multiplicative
import Conjectures.EmberEdisonNumberTheory.OeisA298826LocalFactors.LocalFactors





 

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826PrimePowerMatrixSum

open Finset Nat
open Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution
open Conjectures.EmberEdisonNumberTheory.OeisA298826LocalFactors

 

 
def tau : ArithmeticFunction ℤ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)


 
theorem tau_apply_prime_pow {p j : ℕ} (hp : p.Prime) :
    tau (p ^ j) = (j : ℤ) + 1 := by
  unfold tau
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  have hval : ∀ i ∈ Finset.range (j + 1),
      ((ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (p ^ i) = 1 := by
    intro i hi
    rw [ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
    norm_num
  calc
    (∑ i ∈ Finset.range (j + 1), ((ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (p ^ i))
        = ∑ _i ∈ Finset.range (j + 1), (1 : ℤ) := by
          rw [Finset.sum_congr rfl (fun i hi => hval i hi)]
    _ = ((j + 1 : ℕ) : ℤ) := by
          simp [Finset.sum_const, Finset.card_range, Nat.cast_add]
    _ = (j : ℤ) + 1 := by push_cast; ring

 

 
theorem a_eq_tau_mul_G : a = tau * G := rfl


 
theorem a_apply_prime_pow_eq_sum {p e : ℕ} (hp : p.Prime) :
    a (p ^ e) = ∑ k ∈ Finset.range (e + 1), tau (p ^ (e - k)) * G (p ^ k) := by
  rw [a_eq_tau_mul_G, ArithmeticFunction.mul_apply]
  symm
  refine Finset.sum_nbij (fun k : ℕ => (p ^ (e - k), p ^ k)) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k ≤ e := by
      have hk'' := Finset.mem_range.mp hk
      omega
    rw [mem_divisorsAntidiagonal]
    refine ⟨?_, pow_ne_zero e hp.ne_zero⟩
    rw [← pow_add]
    congr 1
    omega
  · simp only [Set.InjOn, Finset.mem_coe]
    intro x _ y _ hmap
    exact Nat.pow_right_injective hp.two_le (congrArg Prod.snd hmap)
  · rw [Set.SurjOn, Set.subset_def]
    intro y hy
    simp only [Finset.mem_coe, mem_divisorsAntidiagonal] at hy
    rcases y with ⟨d, m⟩
    rcases hy with ⟨hdm, _⟩
    have hd : d ∣ p ^ e := by rw [← hdm]; exact Nat.dvd_mul_right d m
    have hm : m ∣ p ^ e := by rw [← hdm]; exact Nat.dvd_mul_left m d
    rcases (Nat.dvd_prime_pow hp).mp hd with ⟨i, _, rfl⟩
    rcases (Nat.dvd_prime_pow hp).mp hm with ⟨j, _, rfl⟩
    have hie : i + j = e := by
      apply Nat.pow_right_injective hp.two_le
      calc
        p ^ (i + j) = p ^ i * p ^ j := pow_add p i j
        _ = p ^ e := hdm
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · show (p ^ (e - j), p ^ j) = (p ^ i, p ^ j)
      rw [show e - j = i by omega]
  · intro k hk
    rfl


 
theorem localEulerCoeff_eq_G_prime_pow {p j : ℕ} (hp : p.Prime) :
    localEulerCoeff p j = G (p ^ j) := by
  by_cases hj0 : j = 0
  · subst j
    rw [G_apply_prime_pow hp]
    simp [localEulerCoeff]
  by_cases hj1 : j = 1
  · subst j
    rw [G_apply_prime_pow hp]
    simp [localEulerCoeff]
  by_cases hj2 : j = 2
  · subst j
    rw [G_apply_prime_pow hp]
    simp [localEulerCoeff]
  rw [G_apply_prime_pow hp]
  simp [localEulerCoeff, hj0, hj1, hj2]


 
theorem a_apply_prime_pow_eq_localConv {p e : ℕ} (hp : p.Prime) :
    a (p ^ e) = localConv p e := by
  rw [a_apply_prime_pow_eq_sum hp]
  unfold localConv
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ e := by
    have hk'' := Finset.mem_range.mp hk
    omega
  rw [localEulerCoeff_eq_G_prime_pow hp, tau_apply_prime_pow hp]
  have hcast : ((e - k : ℕ) : ℤ) + 1 = (((e + 1 : ℕ) : ℤ) - (k : ℤ)) := by
    have h1 : (e - k : ℕ) + 1 = e + 1 - k := by omega
    have h2 : ((e - k : ℕ) : ℤ) + 1 = ((e + 1 - k : ℕ) : ℤ) := by exact_mod_cast h1
    calc
      ((e - k : ℕ) : ℤ) + 1 = ((e + 1 - k : ℕ) : ℤ) := h2
      _ = (((e + 1 : ℕ) : ℤ) - (k : ℤ)) := by
          rw [Nat.cast_sub (by omega : k ≤ e + 1)]
  rw [hcast]
  ring


 
theorem a_apply_prime_pow {p e : ℕ} (hp : p.Prime) :
    a (p ^ e) = if e = 0 then 1 else if p = 2 then (e : ℤ) - 1 else 1 - (e : ℤ) := by
  rw [a_apply_prime_pow_eq_localConv hp, localConv_cases]

 

 
theorem zeta_mul_zeta_mul_G_eq_a :
    (ArithmeticFunction.zeta * ArithmeticFunction.zeta * G) = a := rfl


 
theorem a298825_matrix_sum_eq_mul_a (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors,
      (∑ e ∈ d.divisors.filter (fun e => e ∣ j),
        (ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
      (∑ f ∈ (n / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) =
    (n : ℤ) * a n := by
  rw [a298826_matrix_crt_convolution n hn, zeta_mul_zeta_mul_G_eq_a]


 
theorem a298825_matrix_sum_prime_pow {p e : ℕ} (hp : p.Prime) :
    (∑ j ∈ Finset.Icc 1 (p ^ e), ∑ d ∈ (p ^ e).divisors,
      (∑ k ∈ d.divisors.filter (fun k => k ∣ j),
        (ArithmeticFunction.moebius k : ℤ) * (k : ℤ)) *
      (∑ f ∈ ((p ^ e) / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) =
    (p ^ e : ℤ) *
      (if e = 0 then 1 else if p = 2 then (e : ℤ) - 1 else 1 - (e : ℤ)) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
  rw [a298825_matrix_sum_eq_mul_a (p ^ e) (Nat.pow_pos (a := p) (n := e) hp0),
    a_apply_prime_pow hp]
  simp only [Nat.cast_pow]

end Conjectures.EmberEdisonNumberTheory.OeisA298826PrimePowerMatrixSum
