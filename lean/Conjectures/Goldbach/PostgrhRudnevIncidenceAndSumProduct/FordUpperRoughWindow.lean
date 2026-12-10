import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpper
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperRough

namespace Conjectures.Goldbach.Ford

open Finset

/-- Sum the rough cofactor counts over primes lying in a divisor window. -/
theorem rough_prime_window_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (P : Finset ℕ) (B : ℕ → Finset ℕ) (Y Z N : ℝ),
      0 < Y → 2 ≤ Z → 0 ≤ N →
      (∀ p ∈ P, p.Prime ∧ Z ≤ (p : ℝ) ∧ Real.log (Y / p) ∈ divisorWindows a) →
      (∀ p ∈ P, ∀ b ∈ B p, p ≤ b ∧ (p : ℝ)*b ≤ N ∧
        ∀ q : ℕ, q.Prime → q ∣ b → p < q) →
      (∑ p ∈ P, ((B p).card : ℝ)) ≤ C*N*windowLength a/(Real.log Z)^2 := by
  classical
  obtain ⟨C, hC, H⟩ := rough_large_cofactor_count
  refine ⟨16*C, by positivity, ?_⟩
  intro a P B Y Z N hY hZ hN hP hB
  have hlog : 0 < Real.log Z := Real.log_pos (by linarith)
  have hprime (p : ℕ) (hp : p ∈ P) :
      ((B p).card : ℝ) ≤ (C*N/Real.log Z) * (p:ℝ)⁻¹ := by
    obtain ⟨hpr, hZp, _⟩ := hP p hp
    have hpp : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hZp' : 2 ≤ (p:ℝ) := hZ.trans hZp
    have hN' : 0 ≤ N/(p:ℝ) := div_nonneg hN hpp.le
    have hsize (b : ℕ) (hb : b ∈ B p) : (p:ℝ) ≤ b ∧ (b:ℝ) ≤ N/p := by
      obtain ⟨hpb, hNb, _⟩ := hB p hp b hb
      exact ⟨by exact_mod_cast hpb, (le_div_iff₀ hpp).mpr (by linarith only [hNb])⟩
    have hcnt := H (B p) p (N/p) hZp' hN' hsize
      (fun b hb q hq hdiv => by exact_mod_cast (hB p hp b hb).2.2 q hq hdiv)
    calc
      _ ≤ C*(N/p)/Real.log p := hcnt
      _ ≤ C*(N/p)/Real.log Z := div_le_div_of_nonneg_left (by positivity) hlog
        (Real.log_le_log (by linarith) hZp)
      _ = _ := by ring
  have hsub : P.filter (fun p : ℕ => Real.log (Y/p) ∈ divisorWindows a) = P :=
    filter_eq_self.mpr (fun p hp => (hP p hp).2.2)
  have hm := prime_mass_in_divisor_windows a P hY (by linarith : 1 < Z)
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
  rw [hsub] at hm
  calc
    _ ≤ ∑ p ∈ P, (C*N/Real.log Z) * (p:ℝ)⁻¹ := sum_le_sum hprime
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (C*N/Real.log Z)*(16*windowLength a/Real.log Z) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end Conjectures.Goldbach.Ford
