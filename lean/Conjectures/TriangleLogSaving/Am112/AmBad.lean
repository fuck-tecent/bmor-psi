import Conjectures.TriangleLogSaving.Am112.AmSpec
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace PairBudget
open Finset
noncomputable section

def bad (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ k then ArithmeticFunction.vonMangoldt k else 0

theorem bad_nonneg (P : Finset ℕ) (k : ℕ) : 0 ≤ bad P k := by
  unfold bad
  apply sum_nonneg
  intro p _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem bad_ge {P : Finset ℕ} {p k : ℕ} (hp : p ∈ P) (hd : p ∣ k) :
    ArithmeticFunction.vonMangoldt k ≤ bad P k := by
  unfold bad
  have hnn (b : ℕ) (_hb : b ∈ P) :
      0 ≤ if b ∣ k then ArithmeticFunction.vonMangoldt k else 0 := by
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  calc
    ArithmeticFunction.vonMangoldt k = (if p ∣ k then ArithmeticFunction.vonMangoldt k else 0) :=
      (ite_eq_left hd).symm
    _ ≤ _ := single_le_sum hnn hp

theorem bad_one_prime {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (S : Finset ℕ) (hs : ∀ n ∈ S, n ≤ M) :
    (∑ n ∈ S, if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) ≤ Real.log M := by
  classical
  let F := S.filter (fun n => p ∣ n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  let Z := p^(Nat.log p M)
  have hZ : 0 < Z := pow_pos hp.pos _
  have hsub : F ⊆ Z.divisors := by
    intro n hn
    have ⟨hS,hpd,hne⟩ := mem_filter.mp hn
    obtain ⟨q,k,hq,hk,he⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
    rw [←he] at hpd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpd)
    have hkl : k ≤ Nat.log p M := Nat.le_log_of_pow_le hp.one_lt (he.trans_le (hs n hS))
    exact Nat.mem_divisors.mpr ⟨he ▸ pow_dvd_pow p hkl,hZ.ne'⟩
  have hsum : (∑ n ∈ S, if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) =
      ∑ n ∈ F, ArithmeticFunction.vonMangoldt n := by
    unfold F
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : p ∣ n <;> by_cases hz : ArithmeticFunction.vonMangoldt n = 0 <;>
      simp [h,hz]
  rw [hsum]
  calc
    _ ≤ ∑ n ∈ Z.divisors, ArithmeticFunction.vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log Z := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (by exact_mod_cast hZ) (by exact_mod_cast Nat.pow_log_le_self p hM.ne')

theorem bad_shift_sum (y N h : ℕ) (hN : 0 < N) (hh : h ≤ N) :
    (∑ n ∈ Icc 1 N, bad y.primesLE (n+h)) ≤ (y:ℝ)*Real.log (2*(N:ℝ)) := by
  classical
  let F := (Icc 1 N).image (fun n => n+h)
  have he : (∑ n ∈ Icc 1 N, bad y.primesLE (n+h)) = ∑ n ∈ F, bad y.primesLE n := by
    unfold F
    rw [sum_image (by intro a _ b _ he; exact Nat.add_right_cancel he)]
  have hs : ∀ n ∈ F, n ≤ 2*N := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have hmn := (mem_Icc.mp hm).2
    omega
  have hc : y.primesLE.card ≤ y := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact (card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])
  have hlog : 0 ≤ Real.log (2*(N:ℝ)) := Real.log_nonneg (by
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  rw [he]
  unfold bad
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ y.primesLE, Real.log (2 * (N:ℝ)) := by
      apply sum_le_sum
      intro p hp
      exact_mod_cast bad_one_prime (Nat.prime_of_mem_primesLE hp) (by omega : 0 < 2*N) F hs
    _ = (y.primesLE.card:ℝ)*Real.log (2*(N:ℝ)) := by simp [sum_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog

theorem bad_sum (y N h : ℕ) (hh : h ≤ N) :
    (∑ n ∈ Icc 1 N, (bad y.primesLE n + bad y.primesLE (n+h))) ≤
      2*(y:ℝ)*Real.log (2*(N:ℝ)) := by
  by_cases hN : 0 < N
  · have h0 := bad_shift_sum y N 0 hN (Nat.zero_le _)
    simp only [Nat.add_zero] at h0
    have h1 := bad_shift_sum y N h hN hh
    rw [sum_add_distrib]
    linarith
  · have h0 : N = 0 := by omega
    subst N
    simp

end
end PairBudget
