import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P057

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.GenSum.
Source SHA256 e70031212e2f189389df0be9d6c9a826f60cbc72a76e91d50fde1243d5950294; Git blob 1f562e4595a7252844a29b570345825887bc008e.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Step 2 summed over the primes `q` and the moduli `h`

A generic family of rough moduli `h i` (`i ∈ I`) with coefficients `κ i` and weights `ω i`.
For the Type I sums, `I` is the set of `d ≤ U` (with `h = d`, `κ = ν(d)`, `ω = log(v/d)`) or
the set of pairs `(d, ℓ)` (with `h = d ℓ`, `κ = -μ(d) Λ(ℓ) R_z(d ℓ)`, `ω = 1`).
-/

namespace KcShiftP71.TypeI

open Finset

/-- Step 2 summed over `q ∈ Q` and `i ∈ I`. -/
theorem step2_sum (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (hN : N ≠ 0) (a : ℕ)
    (hcop : Nat.Coprime a N.natAbs) (R : ℕ)
    (Q : Finset ℕ) (G : ℕ → ℝ) (n : ℕ → ℕ)
    (hQ : ∀ q ∈ Q, G q ≠ 0 → q.Prime ∧ N.natAbs < q ∧ ((n q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N ∧
      n q ≠ 0)
    {ι : Type*} (I : Finset ι) (h : ι → ℕ) (κ : ι → ℝ) (ω : ι → ℕ → ℝ)
    (hI : ∀ i ∈ I, h i ≠ 0 ∧ (κ i ≠ 0 → Rz z (h i) = 1)) :
    |∑ q ∈ Q, G q * ∑ i ∈ I, κ i * (if h i ∣ n q then ω i (n q) * Rz z (n q / h i) else 0) -
      ∑ q ∈ Q, G q * ∑ i ∈ I, κ i *
        ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
          (ArithmeticFunction.moebius e : ℝ) * (if h i * e ∣ n q then ω i (n q) else 0)| ≤
      ∑ q ∈ Q, |G q| * ∑ i ∈ I, |κ i| *
        ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1),
          (if h i * e ∣ n q then |ω i (n q)| else 0) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro q hq
  rw [← mul_sub, abs_mul]
  by_cases hG : G q = 0
  · rw [hG, abs_zero, zero_mul, zero_mul]
  obtain ⟨hqp, hqN, hnq, hn0⟩ := hQ q hq hG
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub, abs_mul]
  by_cases hκ : κ i = 0
  · rw [hκ, abs_zero, zero_mul, zero_mul]
  obtain ⟨hh0, hR⟩ := hI i hi
  exact mul_le_mul_of_nonneg_left
    (step2_point z hz hN hcop hqp hqN hnq hn0 hh0 (hR hκ) R (ω i (n q))) (abs_nonneg _)

/-- The window of `q` with `u ≤ a q + N ≤ v` is the interval `(⌈(u - N)/a⌉ - 1, ⌊(v - N)/a⌋]`. -/
theorem window_iff (a : ℕ) (ha : 1 ≤ a) (N : ℤ) (u v : ℝ) (hu : (N : ℝ) < u) (q : ℕ) :
    (u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v) ↔
      q ∈ Ioc (Nat.ceil ((u - N) / a) - 1) (Nat.floor ((v - N) / a)) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hA : 0 < (u - N) / a := div_pos (by linarith) ha0
  have hc1 : 1 ≤ Nat.ceil ((u - N) / a) := Nat.one_le_iff_ne_zero.mpr
    (by intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  rw [Finset.mem_Ioc]
  have e1 : u ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ↔ (u - N) / a ≤ q := by
    rw [div_le_iff₀ ha0]; constructor <;> intro h <;> linarith
  have e2 : (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v ↔ (q : ℝ) ≤ (v - N) / a := by
    rw [le_div_iff₀ ha0]; constructor <;> intro h <;> linarith
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : Nat.ceil ((u - N) / a) ≤ q := Nat.ceil_le.mpr h1
    have h4 : 0 ≤ (v - N) / a := le_trans (by positivity) h2
    exact ⟨by omega, Nat.le_floor h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : Nat.ceil ((u - N) / a) ≤ q := by omega
    refine ⟨Nat.ceil_le.mp h3, ?_⟩
    have h4 : 0 ≤ (v - N) / a := by
      by_contra hneg
      push_neg at hneg
      rw [Nat.floor_eq_zero.mpr (by linarith)] at h2
      omega
    exact (Nat.le_floor_iff h4).mp h2

end KcShiftP71.TypeI

end SourcePart001

