import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.VendorSwitchDoubleMass




















namespace Conjectures.Goldbach.Maynard11over21.RationalPhaseMass

open Finset MeasureTheory Filter
open DistributionSwitch
open DistributionSwitch.Additive
open DistributionSwitch.Double
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open Erdos287.PairPrimeMoment Erdos287.SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

noncomputable section



private theorem phase_int_mul (n : ℤ) (α : ℝ) :
    phase ((n + 1 : ℤ) * α) = phase (n * α) * phase α := by
  push_cast
  rw [add_mul, one_mul, phase_add]


theorem norm_dirichlet_Icc_le_inv (a b : ℤ) (α : ℝ) (hα : δ α ≠ 0) :
    ‖∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α)‖ ≤ 1 / (2 * δ α) := by
  by_cases hab : a ≤ b
  · set N : ℕ := (b - a + 1).toNat
    have hsum :
        ∑ n ∈ Finset.Icc a b, phase ((n : ℝ) * α) =
          ∑ k ∈ Finset.range N, phase (((a + (k : ℤ) : ℤ) : ℝ) * α) := by
      refine Finset.sum_bij (fun n _ => (n - a).toNat) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_range]
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        rw [Finset.mem_Icc] at hn
        have : a + ((n - a).toNat : ℤ) = n := by omega
        rw [this]
    rw [hsum]
    have htel :
        (phase α - 1) * ∑ k ∈ Finset.range N, phase (((a + (k : ℤ) : ℤ) : ℝ) * α) =
          phase (((a + (N : ℤ) : ℤ) : ℝ) * α) - phase ((a : ℝ) * α) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hstep : phase α * phase (((a + (m : ℤ) : ℤ) : ℝ) * α) =
            phase (((a + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
          rw [mul_comm, ← phase_add]
          congr 1
          push_cast
          ring
        calc
          phase (((a + (m : ℤ) : ℤ) : ℝ) * α) - phase ((a : ℝ) * α) +
              (phase α - 1) * phase (((a + (m : ℤ) : ℤ) : ℝ) * α)
            = phase α * phase (((a + (m : ℤ) : ℤ) : ℝ) * α) - phase ((a : ℝ) * α) := by ring
          _ = _ := by rw [hstep]
    have hδpos : 0 < δ α := lt_of_le_of_ne (δ_nonneg α) (Ne.symm hα)
    have hlow : 4 * δ α ≤ ‖phase α - 1‖ := phase_lower α
    have hlow_pos : 0 < ‖phase α - 1‖ := lt_of_lt_of_le (by positivity) hlow
    have htop : ‖(phase α - 1) * ∑ k ∈ Finset.range N, phase (((a + (k : ℤ) : ℤ) : ℝ) * α)‖ ≤ 2 := by
      rw [htel]
      calc
        ‖phase (((a + (N : ℤ) : ℤ) : ℝ) * α) - phase ((a : ℝ) * α)‖
          ≤ ‖phase (((a + (N : ℤ) : ℤ) : ℝ) * α)‖ + ‖phase ((a : ℝ) * α)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_phase, norm_phase]
        _ = 2 := by norm_num
    rw [norm_mul] at htop
    have h1 : ‖∑ k ∈ Finset.range N, phase (((a + (k : ℤ) : ℤ) : ℝ) * α)‖ ≤ 2 / ‖phase α - 1‖ :=
      (le_div_iff₀' hlow_pos).mpr htop
    refine h1.trans ?_
    calc
      2 / ‖phase α - 1‖ ≤ 2 / (4 * δ α) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow
      _ = 1 / (2 * δ α) := by ring
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]
    have hδpos : 0 ≤ δ α := δ_nonneg α
    positivity


end
end Conjectures.Goldbach.Maynard11over21.RationalPhaseMass
