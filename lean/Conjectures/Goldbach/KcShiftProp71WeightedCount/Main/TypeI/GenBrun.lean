import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Brun
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Rough

/-!
# Step 2 of Proposition I.8.3 at the shift, pointwise in `v`

For `v = a q + N` (with (7.1)) and a rough divisor `h` of `v`,
`R_z(v / h) = Σ_(e ∣ Π_a, e ∣ v, ω(e) ≤ R) μ(e) + O(#{e ∣ Π_a : e ∣ v, ω(e) = R + 1})`,
and for `e ∣ Π_a` the conditions `h ∣ v`, `e ∣ v` combine to `h e ∣ v`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- A rough number is prime to every divisor of `Π_a`. -/
theorem coprime_of_rough_of_dvd_Pia (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a : ℕ) {h e : ℕ}
    (hh : h ≠ 0) (hR : Rz z h = 1) (he : e ∣ Pia z N a) : Nat.Coprime h e := by
  apply Nat.coprime_of_dvd
  intro p hp hph hpe
  have h1 := (Rz_eq_one_iff z hh).mp hR p hp hph
  have h2 := ((prime_dvd_Pia_iff z hz N a p hp).mp (hpe.trans he)).1
  linarith

/-- The divisors of `gcd(v, Π)` are the divisors of `Π` dividing `v`. -/
theorem divisors_gcd_eq (v P : ℕ) (hP : P ≠ 0) :
    (Nat.gcd v P).divisors = P.divisors.filter (fun e => e ∣ v) := by
  ext e
  rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨h1, _⟩
    exact ⟨⟨h1.trans (Nat.gcd_dvd_right v P), hP⟩, h1.trans (Nat.gcd_dvd_left v P)⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨Nat.dvd_gcd h2 h1, Nat.gcd_ne_zero_right hP⟩

theorem Pia_ne_zero (z : ℝ) (N : ℤ) (a : ℕ) : Pia z N a ≠ 0 :=
  (squarefree_Pia z N a).ne_zero

/-- Brun's truncation for `1_((v, Π) = 1)`. -/
theorem brun_coprime (z : ℝ) (N : ℤ) (a v R : ℕ) :
    |(∑ e ∈ (Pia z N a).divisors.filter (fun e => e ∣ v ∧ e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ)) - (if Nat.Coprime v (Pia z N a) then 1 else 0)| ≤
      (((Pia z N a).divisors.filter (fun e => e ∣ v ∧ e.primeFactors.card = R + 1)).card : ℝ) := by
  have hP := Pia_ne_zero z N a
  have hsq : Squarefree (Nat.gcd v (Pia z N a)) :=
    (squarefree_Pia z N a).squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have hb := brun_truncation hsq R
  rw [divisors_gcd_eq v _ hP, Finset.filter_filter, Finset.filter_filter] at hb
  have hc : (Nat.gcd v (Pia z N a) = 1) = Nat.Coprime v (Pia z N a) := rfl
  simp only [hc] at hb
  exact hb

/-- Step 2 at one `v` and one rough modulus `h`. -/
theorem step2_point (z : ℝ) (hz : 0 ≤ z) {a q : ℕ} {N : ℤ} (hN : N ≠ 0)
    (hcop : Nat.Coprime a N.natAbs) (hq : q.Prime) (hqN : N.natAbs < q)
    {v h : ℕ} (hv : (v : ℤ) = (a : ℤ) * (q : ℤ) + N) (hv0 : v ≠ 0) (hh0 : h ≠ 0)
    (hR : Rz z h = 1) (R : ℕ) (ω : ℝ) :
    |(if h ∣ v then ω * Rz z (v / h) else 0) -
        ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
          (ArithmeticFunction.moebius e : ℝ) * (if h * e ∣ v then ω else 0)| ≤
      ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1),
        (if h * e ∣ v then |ω| else 0) := by
  have hP := Pia_ne_zero z N a
  -- `h e ∣ v ↔ h ∣ v ∧ e ∣ v` for `e ∣ Π`
  have hiff : ∀ e ∈ (Pia z N a).divisors, (h * e ∣ v ↔ h ∣ v ∧ e ∣ v) := by
    intro e he
    have hc := coprime_of_rough_of_dvd_Pia z hz N a hh0 hR (Nat.dvd_of_mem_divisors he)
    constructor
    · intro hd
      exact ⟨(Dvd.intro e rfl).trans hd, (Dvd.intro_left h rfl).trans hd⟩
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h1 h2
  by_cases hhv : h ∣ v
  · rw [if_pos hhv, Rz_quot_eq z hz hN hcop hq hqN hv hv0 hhv hR]
    have e1 : ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ) * (if h * e ∣ v then ω else 0) =
        ω * ∑ e ∈ (Pia z N a).divisors.filter (fun e => e ∣ v ∧ e.primeFactors.card ≤ R),
          (ArithmeticFunction.moebius e : ℝ) := by
      rw [Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h1 : e.primeFactors.card ≤ R <;> by_cases h2 : e ∣ v <;>
        simp [h1, h2, hhv, hiff e he] <;> ring
    have e2 : ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1),
        (if h * e ∣ v then |ω| else 0) =
        |ω| * (((Pia z N a).divisors.filter
          (fun e => e ∣ v ∧ e.primeFactors.card = R + 1)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, ← Finset.filter_filter,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h1 : e.primeFactors.card = R + 1 <;> by_cases h2 : e ∣ v <;>
        simp [h1, h2, hhv, hiff e he]
    rw [e1, e2, ← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (brun_coprime z N a v R) (abs_nonneg ω)
  · rw [if_neg hhv]
    have hz0 : ∀ e ∈ (Pia z N a).divisors, ¬ h * e ∣ v := fun e he hd =>
      hhv ((hiff e he).mp hd).1
    rw [Finset.sum_eq_zero (fun e he => by
      rw [if_neg (hz0 e (Finset.mem_filter.mp he).1), mul_zero])]
    rw [sub_zero, abs_zero]
    exact Finset.sum_nonneg (fun e _ => by split_ifs <;> simp)

end KcShiftP71.TypeI
