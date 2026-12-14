import Mathlib
open MeasureTheory
open scoped BigOperators
namespace DavenportCompletionL1
noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

def kernel (P : ℕ) (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 P, phase (-t*(n:ℝ))

private theorem phase_cont : Continuous phase := by unfold phase; fun_prop

theorem continuous_kernel (P : ℕ) : Continuous (kernel P) := by
  unfold kernel
  exact continuous_finsetSum _ (fun _ _ => phase_cont.comp (continuous_neg.mul continuous_const))

private theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_z (n : ℤ) : phase (n:ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

private theorem phase_conj (t : ℝ) : phase (-t) = (starRingEnd ℂ) (phase t) := by
  rw [phase, phase, ← Complex.exp_conj]
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_pow (t : ℝ) (n : ℕ) : phase (t*(n:ℝ)) = phase t ^ n := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem kernel_norm_le_card (P : ℕ) (t : ℝ) : ‖kernel P t‖ ≤ P := by
  unfold kernel
  exact (norm_sum_le _ _).trans_eq (by simp [phase_norm, Nat.card_Icc])

theorem kernel_norm_reflect (P : ℕ) (t : ℝ) :
    ‖kernel P (1-t)‖ = ‖kernel P t‖ := by
  have h : kernel P (1-t) = (starRingEnd ℂ) (kernel P t) := by
    unfold kernel
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    have he : -(1-t)*(n:ℝ) = ((-(n:ℤ):ℤ):ℝ) + -(-t*(n:ℝ)) := by push_cast; ring
    rw [he, phase_add, phase_z, one_mul, phase_conj]
  rw [h, Complex.norm_conj]

private theorem chord (t : ℝ) (ht : 0 ≤ t) (hT : t ≤ 1/2) :
    (4:ℝ)*t ≤ ‖phase (-t)-1‖ := by
  have hc := Real.mul_le_sin (show 0 ≤ Real.pi*t by positivity)
    (show Real.pi*t ≤ Real.pi/2 by nlinarith [Real.pi_pos])
  have he : 2/Real.pi*(Real.pi*t) = 2*t := by
    field_simp [Real.pi_ne_zero]
  rw [he] at hc
  have H : phase (-t) = Complex.exp (Complex.I * (((-(2*Real.pi*t)):ℝ):ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [H, Complex.norm_exp_I_mul_ofReal_sub_one,
    show -(2*Real.pi*t)/2 = -(Real.pi*t) by ring, Real.sin_neg,
    Real.norm_eq_abs, show 2 * -Real.sin (Real.pi*t) = -(2*Real.sin (Real.pi*t)) by ring,
    abs_neg, abs_of_nonneg (show 0 ≤ 2*Real.sin (Real.pi*t) by linarith)]
  linarith

/-- A pointwise reciprocal bound on the first half of the integration interval. -/
theorem kernel_norm_le_inverse (P : ℕ) {t : ℝ} (ht : 0 < t) (hT : t ≤ 1/2) :
    ‖kernel P t‖ ≤ 1/t := by
  let z := phase (-t)
  have hc : (4:ℝ)*t ≤ ‖z-1‖ := chord t ht.le hT
  have hz : z ≠ 1 := by
    intro hz'
    rw [hz', sub_self, norm_zero] at hc
    linarith
  have hI : Finset.Icc 1 P = Finset.Ico 1 (P+1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hK : kernel P t = z * ∑ n ∈ Finset.range P, z^n := by
    unfold kernel
    rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [phase_pow]
    simp only [z, pow_succ, add_comm 1 n, mul_comm]
  rw [hK, norm_mul, phase_norm, one_mul, geom_sum_eq hz, norm_div]
  have htop : ‖z^P-1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    norm_num [z, norm_pow, phase_norm]
  have hbot : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  calc
    _ ≤ 2/‖z-1‖ := div_le_div_of_nonneg_right htop hbot.le
    _ ≤ 1/t := by
      rw [div_le_div_iff₀ hbot ht]
      linarith

/-- One-dimensional L¹ bound for the Dirichlet kernel in the corrected Wooley
window-completion argument. Only this estimate, not any claim about minor arc
moments, is established here. -/
theorem integral_kernel_norm_le (P : ℕ) (hP : 2 ≤ P) :
    (∫ t : ℝ in (0:ℝ)..1, ‖kernel P t‖) ≤ 2*(1+Real.log P) := by
  have hP2 : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hp : 0 < (P:ℝ) := by linarith
  let X : ℝ := 1/P
  have hX0 : 0 < X := by dsimp [X]; positivity
  have hX : X ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hP2
  let f (t : ℝ) := ‖kernel P t‖
  have hf : Continuous f := (continuous_kernel P).norm
  have hlo : (∫ t : ℝ in (0:ℝ)..X, f t) ≤ 1 := by
    calc
      _ ≤ ∫ _ : ℝ in (0:ℝ)..X, (P:ℝ) :=
        intervalIntegral.integral_mono_on hX0.le (hf.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun t _ => kernel_norm_le_card P t)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; exact one_div_mul_cancel hp.ne'
  have hu0 : 0 ∉ Set.uIcc X (1/2) := by
    rw [Set.uIcc_of_le hX]
    exact fun h => (not_le_of_gt hX0) h.1
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume X (1/2) :=
    (continuousOn_inv₀.mono (fun _ ht => by
      rw [Set.uIcc_of_le hX] at ht
      exact ne_of_gt (hX0.trans_le ht.1))).intervalIntegrable
  have hhi : (∫ t : ℝ in X..(1/2:ℝ), f t) ≤ Real.log P := by
    calc
      _ ≤ ∫ t : ℝ in X..(1/2:ℝ), t⁻¹ := by
        refine intervalIntegral.integral_mono_on hX (hf.intervalIntegrable _ _) hi ?_
        intro t ht
        rw [← one_div]
        exact kernel_norm_le_inverse P (hX0.trans_le ht.1) ht.2
      _ = Real.log ((1/2)/X) := integral_inv hu0
      _ ≤ Real.log P := by
        have hhalf : (1/2:ℝ)/X = (P:ℝ)/2 := by dsimp [X]; field_simp
        rw [hhalf]
        exact Real.log_le_log (by positivity) (by linarith)
  have hr : (∫ t : ℝ in (1/2:ℝ)..1, f t) = ∫ t : ℝ in (0:ℝ)..(1/2:ℝ), f t := by
    calc
      _ = ∫ t : ℝ in (1/2:ℝ)..1, f (1-t) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact (kernel_norm_reflect P t).symm
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left]
        norm_num
  change (∫ t : ℝ in (0:ℝ)..1, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := (1/2:ℝ)) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), hr]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := X) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  linarith

end
end DavenportCompletionL1

