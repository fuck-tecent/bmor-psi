import Conjectures.Tfc.Tf044.Defs
noncomputable section
open MeasureTheory Filter Topology
namespace TF44

variable {ν : ℝ}

theorem mult_sum (hn : 0 < ν) (ξ : ℝ) :
    Summable (fun n : ℕ => (4/(ν+2*(n:ℝ))) * ξ^2 / (ξ^2+(ν+2*(n:ℝ))^2)) := by
  apply (summable_nat_add_iff 1).mp
  refine .of_nonneg_of_le (fun i => by positivity) ?_ (show
      Summable (fun n : ℕ => (4*ξ^2) * (1 / ((n:ℝ)+1)^3)) from
        by simpa using ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))).mul_left (4*ξ^2))
  intro i
  simp only [Nat.cast_add,Nat.cast_one]
  set r := (i:ℝ)+1
  have h : 0 < r := by positivity
  have he : r^3 ≤ (ν+2*r)*(ξ^2+(ν+2*r)^2) := by
    calc
      _ ≤ (ν+2*r)^3 := pow_le_pow_left₀ h.le (by linarith) _
      _ ≤ _ := by rw [pow_succ,mul_comm]; gcongr; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [div_mul_eq_mul_div,div_div,mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) he

theorem mult_nonneg (hn : 0 < ν) (ξ : ℝ) : 0 ≤ mult ν ξ :=
  tsum_nonneg fun i => by positivity

theorem mult_meas (hn : 0 < ν) : Measurable (mult ν) := by
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun ξ : ℝ =>
    ∑ i ∈ Finset.range n, (4/(ν+2*(i:ℝ))) * ξ^2 / (ξ^2+(ν+2*(i:ℝ))^2))
    (fun n => by fun_prop) ?_
  exact tendsto_pi_nhds.mpr fun ξ => (mult_sum hn ξ).hasSum.tendsto_sum_nat

theorem mult_large (hn : 0 < ν) (M : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ ξ : ℝ, R ≤ |ξ| → M ≤ mult ν ξ := by
  obtain ⟨n,h⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop ((ν+2)*M))).exists
  refine ⟨ν+2*n, by positivity, fun ξ hx => ?_⟩
  have hd : 0 < ν+2 := by positivity
  apply le_trans _ ((mult_sum hn ξ).sum_le_tsum (Finset.range n) (fun i _ => by positivity))
  rw [← mul_le_mul_iff_right₀ hd,Finset.mul_sum]
  refine le_trans h (Finset.sum_le_sum (fun i hi => ?_))
  have hi' : (i:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hi
  have hy : (ν+2*i)^2 ≤ ξ^2 := by
    rw [←sq_abs ξ]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hv : ν+2*i ≤ (ν+2)*(i+1) := by nlinarith [mul_nonneg hn.le (Nat.cast_nonneg (α:=ℝ) i)]
  calc
    _ ≤ (ν+2)*(1/(ν+2*i)) := by field_simp; linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      field_simp
      nlinarith [sq_nonneg ξ]
end TF44
