import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace ParityNormalization
noncomputable section
open Finset

private def oddFactor (p : ℕ) : ℝ :=
  if 2 < p then 2*((p:ℝ)+1)/((p:ℝ)-1) else 1

private lemma oddFactor_one_le {p : ℕ} (hp : p.Prime) : 1 ≤ oddFactor p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold oddFactor
  split
  · apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

private def cap (p : ℕ) : ℝ :=
  if p = 2 then 1682/1000 else if p = 3 then 4560/1000 else
  if p = 5 then 2508/1000 else if p = 7 then 1913/1000 else
  if p = 11 then 1450/1000 else if p = 13 then 1332/1000 else
  if p = 17 then 1178/1000 else if p = 19 then 1124/1000 else
  if p = 23 then 1042/1000 else 1

private lemma cap_pos (p : ℕ) : 1 ≤ cap p := by
  unfold cap
  repeat' split <;> try norm_num

private lemma fourth_root_bound {a c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (h : a^4 ≤ c^4*p) : a ≤ c*p^(1/4:ℝ) := by
  by_contra! hf
  have hz := pow_lt_pow_left₀ hf (mul_nonneg hc (Real.rpow_nonneg hp _)) (by decide : 4 ≠ 0)
  rw [mul_pow, ← Real.rpow_mul_natCast hp] at hz
  norm_num at hz
  linarith

private lemma local_cap {p : ℕ} (hp : p.Prime) :
    (p:ℝ)/((p:ℝ)-1) * oddFactor p ≤ cap p * (p:ℝ)^(1/4:ℝ) := by
  apply fourth_root_bound (zero_le_one.trans (cap_pos _)) (Nat.cast_nonneg _)
  by_cases h : p < 29
  · interval_cases p <;> first | exact absurd hp (by decide) | norm_num [oddFactor, cap]
  have h29 : (29:ℝ) ≤ p := by exact_mod_cast (show 29 ≤ p by omega)
  have he : 2 < p := by omega
  have hcap : cap p = 1 := by simp [cap, show p ≠ 2 by omega, show p ≠ 3 by omega,
    show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega, show p ≠ 13 by omega,
    show p ≠ 17 by omega, show p ≠ 19 by omega, show p ≠ 23 by omega]
  have h1 : (p:ℝ)/((p:ℝ)-1) ≤ 29/28 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h2 : oddFactor p ≤ 60/28 := by
    simp only [oddFactor, he, ↓reduceIte]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have hz := mul_le_mul h1 h2 (zero_le_one.trans (oddFactor_one_le hp)) (by norm_num)
  have hpow := pow_le_pow_left₀ (mul_nonneg (div_nonneg (Nat.cast_nonneg p) (by linarith))
    (zero_le_one.trans (oddFactor_one_le hp))) hz 4
  rw [hcap, one_pow, one_mul]
  linarith

private lemma total_cap (A : Finset ℕ) : (∏ p ∈ A, cap p) ≤ 100 := by
  let S : Finset ℕ := {2,3,5,7,11,13,17,19,23}
  calc
    _ ≤ ∏ p ∈ A ∪ S, cap p := prod_le_prod_of_subset_of_one_le₀ subset_union_left
      (fun p _ => zero_le_one.trans (cap_pos p)) (fun p _ _ => cap_pos p)
    _ = ∏ p ∈ S, cap p := by
      symm
      apply prod_subset subset_union_right
      intro p _ hp
      simp only [S, mem_insert, mem_singleton] at hp
      unfold cap
      repeat' split <;> simp_all
    _ ≤ 100 := by norm_num [S, cap, prod_insert]

private lemma totient_ratio {N : ℕ} (hn : 0 < N) :
    (N:ℝ)/(N.totient:ℝ) = ∏ p ∈ N.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
  rw [prod_div_distrib]
  have hφ : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hd (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ)-1 := by
    have := Nat.prime_of_mem_primeFactors h
    exact sub_pos.mpr (by exact_mod_cast this.one_lt)
  apply (div_eq_div_iff hφ.ne' (prod_pos hd).ne').mpr
  have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.totient_mul_prod_primeFactors N)
  push_cast at h
  have heq : (∏ p ∈ N.primeFactors, ((p-1:ℕ):ℝ)) =
      ∏ p ∈ N.primeFactors, ((p:ℝ)-1) := by
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [heq] at h
  linarith

private lemma prod_roots (S : Finset ℕ) :
    (∏ p ∈ S, (p:ℝ)^(1/4:ℝ)) = ((∏ p ∈ S, p : ℕ):ℝ)^(1/4:ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S h ih =>
    simp only [prod_insert h, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _), ih]

end
end ParityNormalization

open ParityNormalization Finset in
theorem Conjectures.Goldbach.AlpogeRouteParityDirichletNormalizedL1 :
    ∀ N : ℕ, 2 ≤ N →
    ((N : ℝ)/(N.totient : ℝ)) * (18 + (if 4 ∣ N then 72 else 18) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
        2*((p : ℝ)+1)/((p : ℝ)-1)) ≤ 9000 * (N : ℝ)^(1/4 : ℝ) := by
  intro N hN
  let A := N.primeFactors
  let P := ∏ p ∈ A, oddFactor p
  have hf : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), 2*((p:ℝ)+1)/((p:ℝ)-1)) = P := by
    rw [prod_filter]
    rfl
  have hP : 1 ≤ P := one_le_prod₀ fun p hp => oddFactor_one_le (Nat.prime_of_mem_primeFactors hp)
  rw [hf]
  have hbound : 18 + (if 4 ∣ N then 72 else 18) * P ≤ 90*P := by split <;> linarith
  have hr : 0 ≤ (N:ℝ)/(N.totient:ℝ) := by positivity
  have hrad : (∏ p ∈ A, p) ≤ N := Nat.le_of_dvd (by omega) N.prod_primeFactors_dvd
  calc
    _ ≤ 90*(((N:ℝ)/(N.totient:ℝ))*P) := by
      linarith only [mul_le_mul_of_nonneg_left hbound hr]
    _ = 90*(∏ p ∈ A, ((p:ℝ)/((p:ℝ)-1))*oddFactor p) := by
      rw [totient_ratio (by omega : 0 < N), prod_mul_distrib]
    _ ≤ 90*(∏ p ∈ A, cap p * (p:ℝ)^(1/4:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply prod_le_prod₀
      · intro p hp
        have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h1.le)))
          (zero_le_one.trans (oddFactor_one_le (Nat.prime_of_mem_primeFactors hp)))
      · intro p hp
        exact local_cap (Nat.prime_of_mem_primeFactors hp)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_roots]
      have hroot := Real.rpow_le_rpow (Nat.cast_nonneg _) (show ((∏ p ∈ A, p:ℕ):ℝ) ≤ N by exact_mod_cast hrad) (by norm_num : (0:ℝ) ≤ 1/4)
      have hh := mul_le_mul (total_cap A) hroot (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
      linarith
