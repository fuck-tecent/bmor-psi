import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace TotalInterior
open Finset
noncomputable section

theorem normalize {N : ℕ} (hN : 0 < N) (a s τ C K : ℝ) (hC : 0 ≤ C)
    (f : ℕ → ℝ) (Q : Finset ℕ) (hQ : Q ⊆ N.divisors)
    (hf : ∀ q ∈ Q, f q ≤ C*(q:ℝ)^s)
    (hb : ((N:ℝ)/(N.totient:ℝ))*(∑ q ∈ N.divisors, ((q:ℝ)/N)^s) ≤ K*(N:ℝ)^τ) :
    (N:ℝ)^a/(N.totient:ℝ)*(∑ q ∈ Q, f q) ≤ C*K*(N:ℝ)^(s+a+τ-1) := by
  let V := ∑ q ∈ N.divisors, ((q:ℝ)/N)^s
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hns := Real.rpow_pos_of_pos hn s
  have he : (∑ q ∈ N.divisors, (q:ℝ)^s) = (N:ℝ)^s*V := by
    rw [show V=∑ q ∈ N.divisors, ((q:ℝ)/N)^s from rfl,mul_sum]
    apply sum_congr rfl
    intro q _
    rw [Real.div_rpow (Nat.cast_nonneg q) hn.le]
    field_simp
  have hsum : (∑ q ∈ Q, f q) ≤ C*((N:ℝ)^s*V) := by
    rw [← he]
    calc
      _ ≤ ∑ q ∈ Q, C*(q:ℝ)^s := sum_le_sum hf
      _ = C*∑ q ∈ Q, (q:ℝ)^s := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hQ
        (fun q _ _ => Real.rpow_nonneg (Nat.cast_nonneg q) _)) hC
  have he₁ : (N:ℝ)^(s+a-1)*N=(N:ℝ)^s*(N:ℝ)^a := by
    rw [← Real.rpow_add_one hn.ne',← Real.rpow_add hn]
    congr 1
    ring
  have he₂ : (N:ℝ)^(s+a-1)*(N:ℝ)^τ=(N:ℝ)^(s+a+τ-1) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  calc
    _ ≤ (N:ℝ)^a/(N.totient:ℝ)*(C*((N:ℝ)^s*V)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (C*(N:ℝ)^(s+a-1))*(((N:ℝ)/(N.totient:ℝ))*V) := by
      calc
        _ = C*((N:ℝ)^s*(N:ℝ)^a)*V/(N.totient:ℝ) := by ring
        _ = _ := by rw [← he₁];ring
    _ ≤ (C*(N:ℝ)^(s+a-1))*(K*(N:ℝ)^τ) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [← he₂];ring

end
end TotalInterior
