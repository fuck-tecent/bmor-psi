import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankCellCancellation
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeICutoff

/-! Removal of the free logarithm and of the lower and upper product
endpoints from a physical Type I cell. -/
namespace RivatSargos2001
open Finset
noncomputable section

theorem hb_logarithmic_modes {ι : Type*} (I : Finset ι) (B : Finset ℕ) (X : ℕ)
    (hB : ∀ n ∈ B, n≤X) (w : ι → ℕ → ℂ) {T : ℝ}
    (ht : ∀ j < X, (∑ h ∈ I, ‖∑ n ∈ B.filter (fun n => j<n), w h n‖) ≤ T) :
    (∑ h ∈ I, ‖∑ n ∈ B, (Real.log n:ℂ)*w h n‖) ≤ Real.log (X:ℝ)*T := by
  let d := fun j : ℕ => Real.log ((j:ℝ)+1)-Real.log (j:ℝ)
  have hd (j : ℕ) : 0≤d j := by
    rcases j with _|j
    · simp [d]
    · dsimp [d]
      apply sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  have hsum (n : ℕ) : (∑ j ∈ range n, d j)=Real.log (n:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; dsimp [d]; ring
  have he (n) (hn : n ∈ B) : (∑ j ∈ range X, if j<n then d j else 0)=Real.log (n:ℝ) := by
    rw [←sum_filter]
    have hf : (range X).filter (fun j => j<n)=range n := by
      ext j; simp only [mem_filter,mem_range]; have := hB n hn; omega
    rw [hf,hsum]
  have hw (h) : (∑ n ∈ B, (Real.log n:ℂ)*w h n) =
      ∑ j ∈ range X, (d j:ℂ)*∑ n ∈ B.filter (fun n => j<n), w h n := by
    simp only [sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    apply sum_congr rfl; intro n hn
    rw [←he n hn,Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl; intro j _
    split_ifs <;> simp
  calc
    _ ≤ ∑ h ∈ I, ∑ j ∈ range X, (d j)*‖∑ n ∈ B.filter (fun n => j<n), w h n‖ := by
      apply sum_le_sum; intro h _
      rw [hw]
      refine (norm_sum_le _ _).trans_eq ?_
      apply sum_congr rfl; intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd j)]
    _ = ∑ j ∈ range X, (d j)*(∑ h ∈ I, ‖∑ n ∈ B.filter (fun n => j<n), w h n‖) := by
      rw [sum_comm]; exact sum_congr rfl (fun _ _ => (mul_sum ..).symm)
    _ ≤ ∑ j ∈ range X, (d j)*T := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (ht j (mem_range.mp hj)) (hd j))
    _ = _ := by rw [←sum_mul,hsum]

private def hbModePhase (z : ℂ) : ℂ := (starRingEnd ℂ z)/(‖z‖:ℂ)

private theorem hb_phase_norm (z : ℂ) : ‖hbModePhase z‖ ≤ 1 := by
  by_cases h : z=0
  · simp [hbModePhase,h]
  · simp [hbModePhase,Complex.norm_real,h]

private theorem hb_phase_id (z : ℂ) : hbModePhase z*z=(‖z‖:ℂ) := by
  by_cases h : z=0
  · simp [h]
  · have hn : (‖z‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [hbModePhase,div_mul_eq_mul_div,div_eq_iff hn,mul_comm (starRingEnd ℂ z) z,Complex.mul_conj']
    rw [pow_two]

theorem hb_mode_phase_linearize {ι : Type*} (I : Finset ι) (v : ι → ℂ) :
    ∃ w : ι → ℂ, (∀ i, ‖w i‖ ≤ 1) ∧ (∑ i ∈ I, ‖v i‖)=‖∑ i ∈ I, w i*v i‖ := by
  refine ⟨fun i => hbModePhase (v i),fun i => hb_phase_norm _,?_⟩
  simp only [hb_phase_id,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]

end
end RivatSargos2001
