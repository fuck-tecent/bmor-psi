import Conjectures.Goldbach.Anon12Artin.Scales
import Conjectures.Goldbach.Anon12Artin.Assembly

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset Filter

def Distribution (both : Bool) (b : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ q ∈ moduli both b X,
    ∃ main : ℝ, 0 ≤ main ∧ main ≤ C * budget both X q * Real.log X ^ dimension both ∧
    ∀ d : ℕ, Squarefree d → d.Coprime q → (∀ r ∈ d.primeFactors, 3 < r) → d ≤ level X ^ 32 →
      |multiples (samples both b X q) (probe both) d - localMass (probability both) d * main| ≤
        step X ^ 950 / q

lemma lcm_test {z q d e : ℕ} (hq : q.Prime) (hd : d ∈ divisors (z^16) (sieving z q))
    (he : e ∈ divisors (z^16) (sieving z q)) :
    Squarefree (Nat.lcm d e) ∧ (Nat.lcm d e).Coprime q ∧
      (∀ r ∈ (Nat.lcm d e).primeFactors, 3 < r) ∧ Nat.lcm d e ≤ z ^ 32 := by
  obtain ⟨hd',hdle⟩ := mem_divisors.mp hd
  obtain ⟨he',hele⟩ := mem_divisors.mp he
  have hpos := Nat.pos_of_mem_divisors hd'
  have hepos := Nat.pos_of_mem_divisors he'
  have hdiv := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd') (Nat.dvd_of_mem_divisors he')
  have hprod := (Nat.mem_divisors.mp hd').2
  have hf := Nat.primeFactors_prod (s := sieving z q) (fun _ hr => (admissible_prob true hr).1)
  have hsf := Nat.squarefree_prod_primeFactors (∏ r ∈ sieving z q, r)
  have hsub := Nat.primeFactors_mono hdiv hprod
  rw [hf] at hsf hsub
  refine ⟨Squarefree.squarefree_of_dvd hdiv hsf, ?_, fun _ hr => (mem_filter.mp (hsub hr)).2.1, ?_⟩
  · apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hqd
    exact (mem_filter.mp (hsub (Nat.mem_primeFactors.mpr
      ⟨hq,hqd,(Nat.lcm_pos hpos hepos).ne'⟩))).2.2 rfl
  · rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add]
    exact (Nat.lcm_le_mul hpos hepos).trans (Nat.mul_le_mul hdle hele)

theorem sieve_bound {both : Bool} {b : ℤ} (hdist : Distribution both b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ q ∈ moduli both b X,
      count (block X) (event both b q) ≤ C * budget both X q := by
  obtain ⟨cost,hcost,hlocal⟩ := hdist
  obtain ⟨factor,hfactor,hnorm⟩ := scaled_normalizer both
  refine ⟨5 + cost/factor, by positivity, ?_⟩
  filter_upwards [hlocal,hnorm,step_large,level_grows.eventually_ge_atTop 2] with X hx hn hs hz
  intro q hq
  obtain ⟨main,hm,hmain,hd⟩ := hx q hq
  have hp := (moduli_bounds hs.1 hs.2.1 hq).1
  have hl : 0 < Real.log X := by linarith [hs.1]
  have hlow : 0 < factor * Real.log X ^ dimension both := by positivity
  have hquot := div_le_div₀ (hm.trans hmain) hmain hlow (hn q)
  have heq : cost * budget both X q * Real.log X ^ dimension both /
      (factor * Real.log X ^ dimension both) = cost/factor * budget both X q := by
    field_simp
  rw [heq] at hquot
  have hu : 1 ≤ level X ^ 16 := one_le_pow₀ (by omega)
  have herr : 0 ≤ step X ^ 950 / (q : ℝ) := by unfold step; positivity
  have hbound := upper (survivors := survivors both b X q (level X)) hu
    (S := sieving (level X) q) (fun _ hr => admissible_prob both hr)
    (probe both) (filter_subset _ _) (fun _ hpt _ hdv => survives hpt hdv) (main := main) herr
    (fun _ hleft _ hright => by
      obtain ⟨hsf,hcop,hpr,hsize⟩ := lcm_test hp hleft hright
      exact hd _ hsf hcop hpr hsize)
  linarith only [cover both b X q hz, hbound, hquot, error_budget hs.1 hs.2.1 hq]

lemma small_sieve {b : ℤ} (hd : Distribution false b) : SmallSieve b := by
  obtain ⟨cost,hcost,hupper⟩ := sieve_bound hd
  refine ⟨cost,hcost,?_⟩
  filter_upwards [hupper] with X hx
  intro q hq
  refine (hx q hq).trans_eq ?_
  simp only [budget, secondFactor, Bool.false_eq_true, ite_false, div_eq_mul_inv, ← inv_pow]
  ring

lemma window_sieve (hd : Distribution true 0) : WindowSieve := by
  obtain ⟨cost,hcost,hupper⟩ := sieve_bound hd
  refine ⟨cost,hcost,?_⟩
  filter_upwards [hupper] with X hx
  intro q hq
  refine (hx q hq).trans_eq ?_
  simp [budget, secondFactor, div_eq_mul_inv, mul_assoc]

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
