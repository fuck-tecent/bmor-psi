import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWave

/-!
Continuity and a uniform bound in the real frequency variable.
All active bases in the imaginary powers are strictly positive.
-/

open Finset ChowlaMajor
noncomputable section
namespace CU.MA

private def Regular {E : Type} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  Continuous f ∧ ∃ b : ℝ, ∀ t : ℝ, ‖f t‖ ≤ b

private theorem regular_sum {E ι : Type} [NormedAddCommGroup E] (s : Finset ι)
    (f : ℝ → ι → E) (hf : ∀ i ∈ s, Regular (fun t => f t i)) :
    Regular (fun t => ∑ i ∈ s, f t i) := by
  classical
  refine ⟨continuous_finsetSum _ fun i hi => (hf i hi).1, ?_⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := (hf i (mem_insert_self i s)).2
    obtain ⟨b,hb⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    refine ⟨a+b, fun t => ?_⟩
    dsimp only
    rw [sum_insert hi]
    exact (norm_add_le _ _).trans (add_le_add (ha t) (hb t))

private theorem regular_term (A : ℂ) {b m n : ℕ} (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    Regular (fun t : ℝ => A * ((b:ℂ) * (m:ℂ) * (n:ℂ)) ^ ((t:ℂ) * Complex.I)) := by
  have hp : 0 < (b:ℝ) * m * n := by positivity
  have he : (b:ℂ) * (m:ℂ) * (n:ℂ) = (((b:ℝ) * m * n : ℝ) : ℂ) := by push_cast; rfl
  rw [he]
  constructor
  · refine continuous_const.mul (Continuous.const_cpow ?_ (Or.inl (by exact_mod_cast hp.ne')))
    fun_prop
  · refine ⟨‖A‖, fun t => ?_⟩
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp]
    simp

variable {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N Z : ℕ)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω : ℝ) (β : ℕ → ℂ)

private theorem wave_regular (r : ℕ) :
    Regular (fun t => G P h Q M N Z j q j_arc ω t β r) := by
  unfold G
  refine regular_sum _ _ fun b hb => regular_sum _ _ fun m hm => regular_sum _ _ fun n hn => ?_
  by_cases he : (b * m * n) % Q = r
  · simp only [ite_eq_left he]
    have hb' := (prodSet_mem_props P (M := 1) (fun _ _ _ => Nat.coprime_one_right _) hb).1
    exact regular_term _ hb' ((Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1)
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)
  · simp only [ite_eq_right he]
    exact ⟨continuous_const,0,fun _ => (norm_zero).le⟩

theorem wave_continuous (r : ℕ) :
    Continuous (fun t => G P h Q M N Z j q j_arc ω t β r) :=
  (wave_regular P h Q M N Z j q j_arc ω β r).1

private theorem pwr_regular :
    Regular (fun t => Pwr P h Q M N Z j q j_arc ω t β) := by
  unfold Pwr
  refine regular_sum _ _ fun r _ => ?_
  obtain ⟨hc,b,hb⟩ := wave_regular P h Q M N Z j q j_arc ω β r
  refine ⟨hc.norm.pow 2,b^2,fun t => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2

theorem pwr_continuous : Continuous (fun t : ℝ => Pwr P h Q M N Z j q j_arc ω t β) :=
  (pwr_regular P h Q M N Z j q j_arc ω β).1

theorem pwr_bounded : ∃ b : ℝ, ∀ t : ℝ, Pwr P h Q M N Z j q j_arc ω t β ≤ b := by
  obtain ⟨b,hb⟩ := (pwr_regular P h Q M N Z j q j_arc ω β).2
  exact ⟨b,fun t => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb t)⟩

theorem pwr_nonneg : ∀ t : ℝ, 0 ≤ Pwr P h Q M N Z j q j_arc ω t β :=
  fun _ => sum_nonneg fun _ _ => sq_nonneg _

end CU.MA
end
