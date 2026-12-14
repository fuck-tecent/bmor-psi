import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs

open Finset Filter
namespace ProbeSieve

private theorem width_point {N u : ℕ} (hu : u ∈ Icc 2 (Nat.sqrt N)) :
    (u:ℝ) * (Width N u:ℝ)^2 ≤ 4 * (N:ℝ)^2 * (u:ℝ)⁻¹ := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
  have huN : u ≤ N := hhi.trans (Nat.sqrt_le_self N)
  have hup : 0 < (u:ℝ) := by exact_mod_cast show 0 < u by omega
  have hm : Width N u * u ≤ 2*N := by
    rw [Width, Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self N u
    omega
  have hr : (Width N u:ℝ) * u ≤ 2 * N := by exact_mod_cast hm
  rw [← div_eq_mul_inv, le_div_iff₀ hup]
  calc
    _ = ((Width N u:ℝ) * u)^2 := by ring
    _ ≤ (2 * (N:ℝ))^2 := by gcongr
    _ = _ := by ring

theorem width_harmonic (N : ℕ) :
    (∑ u ∈ Icc 2 (Nat.sqrt N), (u:ℝ) * (Width N u:ℝ)^2) ≤
      4 * (N:ℝ)^2 * (1 + Real.log (N:ℝ)) := by
  have hs : Icc 2 (Nat.sqrt N) ⊆ Icc 1 N := by
    intro u hu
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
    exact mem_Icc.mpr ⟨by omega, hhi.trans (Nat.sqrt_le_self N)⟩
  refine (sum_le_sum fun u hu => width_point hu).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  exact (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans hh

theorem width_sum (N : ℕ) (hN : 1 ≤ Real.log (N:ℝ)) :
    (∑ u ∈ Icc 2 (Nat.sqrt N), (u:ℝ) * (Width N u:ℝ)^2) ≤
      10 * (N:ℝ)^2 * Real.log (N:ℝ) := by
  refine (width_harmonic N).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hN (sq_nonneg (N:ℝ))]

theorem sum_width : ∀ᶠ N : ℕ in atTop,
    (∑ u ∈ Icc 2 (Nat.sqrt N), (u:ℝ) * (Width N u:ℝ)^2) ≤
      10 * (N:ℝ)^2 * Real.log (N:ℝ) := by
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (ht.eventually (eventually_ge_atTop 1)).mono width_sum

end ProbeSieve
