import Mathlib
namespace OriginSieve
open Finset MeasureTheory
noncomputable section

def wave (t : ℝ) (n : ℕ) := Complex.exp (((t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)

lemma wave_mul (t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    wave t (a*b) = wave t a * wave t b := by
  unfold wave
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← Complex.exp_add]
  push_cast
  congr 1
  ring
private lemma integrable_mul_phase_sep {A : ℝ → ℂ} (hA : Integrable A) (c : ℂ) (m : ℕ) :
    Integrable (fun s : ℝ =>
      A s * Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c) := by
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => A s * Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c) volume := by
    have hcont : Continuous (fun s : ℝ =>
        Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c) := by fun_prop
    have heq : (fun s : ℝ => A s * Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c) =
        (fun s : ℝ => A s * (Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c)) := by
      funext s; ring
    rw [heq]
    exact hA.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  refine (hA.norm.const_mul ‖c‖).mono' hmeas ?_
  filter_upwards with s
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]

lemma separate {ι : Type} (S : Finset ι) (m : ι → ℕ) (w : ι → ℂ)
    (lo hi : ℕ) (A : ℝ → ℂ) (E M B : ℝ) (hb : 0 ≤ B)
    (ha : Integrable A) (hm : ∫ t : ℝ, ‖A t‖ ≤ M)
    (he : ∀ i ∈ S, ‖(∫ t : ℝ, A t * wave t (m i)) -
        (if lo ≤ m i ∧ m i ≤ hi then (1:ℂ) else 0)‖ ≤ E)
    (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (hf : ∀ t ∈ Function.support A, ‖∑ i ∈ S, wave t (m i)*w i‖ ≤ B) :
    ‖∑ i ∈ S.filter (fun i => lo ≤ m i ∧ m i ≤ hi), w i‖ ≤ S.card * E + M*B := by
  let f := fun i t => A t * wave t (m i) * w i
  have hfi : ∀ i ∈ S, Integrable (f i) := fun i _ => integrable_mul_phase_sep ha _ _
  let g := fun t => ∑ i ∈ S, f i t
  have hg : ‖∫ t, g t‖ ≤ M * B := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans (b := ∫ t, ‖A t‖ * B) ?_ ?_
    · apply integral_mono (integrable_finsetSum _ hfi).norm (ha.norm.mul_const B)
      intro t
      change ‖∑ i ∈ S, A t * wave t (m i) * w i‖ ≤ _
      simp only [mul_assoc,← mul_sum,norm_mul]
      by_cases ht : A t = 0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hm hb
  have hh (x y : ℂ) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  refine (hh _ (∫ t, g t)).trans (add_le_add ?_ hg)
  unfold g
  rw [integral_finsetSum _ hfi,sum_filter,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi'
  unfold f
  rw [integral_mul_const, norm_sub_rev]
  have hei := he i hi'
  have hu := mul_le_of_le_one_right (norm_nonneg ((∫ t, A t * wave t (m i)) -
    (if lo ≤ m i ∧ m i ≤ hi then (1:ℂ) else 0))) (hw i hi')
  rw [← norm_mul,sub_mul] at hu
  simpa [ite_mul] using hu.trans hei
end
end OriginSieve
