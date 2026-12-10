import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

open Finset
namespace PrincipalConvolution
noncomputable section

def coeff (c : ℝ) (d : ℕ) : ℝ := if Odd d ∧ Squarefree d then
  ∏ p ∈ d.primeFactors, c/((p:ℝ)-2) else 0

private theorem large_prime {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 2<p :=
  lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le
    (hn.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).symm

theorem nonnegative (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : 0 ≤ coeff c n := by
  unfold coeff
  split_ifs with h
  · apply prod_nonneg
    intro p hp
    have he : (2:ℝ)<p := by exact_mod_cast large_prime h.1 hp
    exact div_nonneg hc (by linarith)
  · rfl

theorem expand (n : ℕ) (ho : Odd n) (hq : Squarefree n) :
    (n:ℝ)*coeff 1 n = ∑ d ∈ n.divisors, coeff 2 d := by
  classical
  let R := fun s : Finset ℕ => ∏ p ∈ s, p
  have hcast : (∏ p ∈ n.primeFactors,(p:ℝ))=n := by
    simpa only [Nat.cast_prod] using congrArg (fun x : ℕ => (x:ℝ)) (Nat.prod_primeFactors_of_squarefree hq)
  have hdiv (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : R s ∣ n := by
    have h := prod_dvd_prod_of_subset s n.primeFactors (fun p : ℕ => p) (mem_powerset.mp hs)
    rwa [Nat.prod_primeFactors_of_squarefree hq] at h
  have hfac (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : (R s).primeFactors=s :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  calc
    _ = ∏ p ∈ n.primeFactors, (p:ℝ)*(1/((p:ℝ)-2)) := by
      rw [prod_mul_distrib,hcast,coeff,if_pos ⟨ho,hq⟩]
    _ = ∏ p ∈ n.primeFactors, (1+2/((p:ℝ)-2)) := by
      apply prod_congr rfl
      intro p hp
      have he : (2:ℝ)<p := by exact_mod_cast large_prime ho hp
      field_simp [show (p:ℝ)-2≠0 by linarith]; ring
    _ = ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, 2/((p:ℝ)-2) := prod_one_add _
    _ = _ := by
      apply sum_bij' (fun s _ => R s) (fun d _ => d.primeFactors)
      · exact fun s hs => Nat.mem_divisors.mpr ⟨hdiv s hs,hq.ne_zero⟩
      · exact fun d hd => mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hq.ne_zero)
      · exact hfac
      · exact fun d hd => Nat.prod_primeFactors_of_squarefree (hq.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)
      · intro s hs
        rw [coeff,if_pos ⟨ho.of_dvd_nat (hdiv s hs),hq.squarefree_of_dvd (hdiv s hs)⟩,hfac s hs]

end
end PrincipalConvolution

open PrincipalConvolution
theorem Conjectures.Goldbach.AlpogeRouteRatiosPrincipalDivisorConvolution : (by
  classical
  exact
    let a : ℕ → ℝ := fun n =>
      if Odd n ∧ Squarefree n then
        ∏ p ∈ n.primeFactors, (1 : ℝ)/((p : ℝ)-2)
      else 0
    let b : ℕ → ℝ := fun n =>
      if Odd n ∧ Squarefree n then
        ∏ p ∈ n.primeFactors, (2 : ℝ)/((p : ℝ)-2)
      else 0
    (∀ n : ℕ, 0 ≤ a n ∧ 0 ≤ b n) ∧
      (∀ n : ℕ, Odd n → Squarefree n → (n : ℝ)*a n = ∑ r ∈ n.divisors, b r) ∧
      ∀ n : ℕ, 1 ≤ n → a n ≤ (∑ r ∈ n.divisors, b r)/(n : ℝ)) := by
  refine ⟨fun n => ⟨nonnegative 1 (by norm_num) n,nonnegative 2 (by norm_num) n⟩,expand,?_⟩
  intro n hn
  change coeff 1 n ≤ (∑ r ∈ n.divisors, coeff 2 r)/(n:ℝ)
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  apply (le_div_iff₀ hp).2
  by_cases h : Odd n ∧ Squarefree n
  · exact le_of_eq ((mul_comm _ _).trans (expand n h.1 h.2))
  · rw [coeff,if_neg h,zero_mul]
    exact sum_nonneg fun d _ => nonnegative 2 (by norm_num) d

