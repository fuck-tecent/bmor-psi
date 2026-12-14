import Mathlib

noncomputable section
open MeasureTheory Metric Set
namespace TF44.Rellich

private theorem meanSq {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℝ → ℝ}
    (hu : MemLp u 2 μ) :
    (∫ x,u x ∂μ)^2 ≤ μ.real univ * ∫ x,u x^2 ∂μ := by
  have h (v : ℝ → ℝ) (hv : MemLp v 2 μ) : ‖hv.toLp v‖^2 = ∫ x,v x^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,sq]
  have h1 : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const _
  have he : inner ℝ (h1.toLp _) (hu.toLp u) = ∫ x,u x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,h1.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,hx,hy,one_mul]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (h1.toLp _) (hu.toLp u)) 2
  rw [sq_abs,mul_pow,h _ h1,h _ hu,he] at hh
  simpa only [one_pow,integral_const,smul_eq_mul,mul_one] using hh

theorem avg_error {δ ε : ℝ} {v : ℝ → ℝ} (hv : MemLp v 2 volume)
    (ht : ∀ z : ℝ, |z| < δ → (∫ x, (v x-v (x-z))^2) ≤ ε) :
    let m := volume.real (ball (0:ℝ) δ)
    let D := fun x => m*v x - ∫ z in ball (0:ℝ) δ, v (x-z)
    MemLp D 2 volume ∧ (∫ x,D x^2) ≤ m^2 * ε := by
  intro m D
  let μ : Measure ℝ := volume.restrict (ball (0:ℝ) δ)
  let : IsFiniteMeasure μ := ⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top ..⟩
  have em : μ.real univ = m := by simp [Measure.real,μ,m]
  let F : ℝ × ℝ → ℝ := fun p => v p.1-v (p.1-p.2)
  have hF : MemLp F 2 (volume.prod μ) :=
    (hv.comp_fst μ).sub ((hv.comp_fst μ).comp_measurePreserving
      (measurePreserving_sub_prod volume μ))
  have hI : Integrable (fun p : ℝ × ℝ => F p ^ 2) (volume.prod μ) := hF.integrable_sq
  have hi : Integrable (fun x => ∫ z,F (x,z)^2 ∂μ) volume := hI.integral_prod_left
  have hm : AEStronglyMeasurable D volume :=
    (hv.aestronglyMeasurable.const_mul m).sub
      (((hv.comp_fst μ).comp_measurePreserving
        (measurePreserving_sub_prod volume μ)).aestronglyMeasurable.integral_prod_right')
  have hh (x : ℝ) : (D x)^2 ≤ m*(∫ z,F (x,z)^2 ∂μ) := by
    have hu : MemLp (fun z => v (x-z)) 2 μ :=
      (hv.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).restrict _
    have hx : MemLp (fun z => F (x,z)) 2 μ := (memLp_const (v x)).sub hu
    have h := meanSq hx
    have e : (∫ z,F (x,z) ∂μ) = D x := by
      dsimp only [F]
      rw [integral_sub (integrable_const (v x)) (hu.integrable (by norm_num)),integral_const,smul_eq_mul,em]
    rw [em,e] at h
    exact h
  have hh' : Integrable (fun x => D x^2) volume := by
    apply (hi.const_mul m).mono' (hm.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh x
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hh',?_⟩
  apply le_trans (integral_mono hh' (hi.const_mul _) hh)
  rw [integral_const_mul,integral_integral_swap hI,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (measureReal_nonneg)
  have e : m*ε = ∫ _ : ℝ, ε ∂μ := by rw [integral_const,smul_eq_mul,em]
  rw [e]
  apply integral_mono_ae hI.integral_prod_right (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact ht z (by simpa [mem_ball,Real.dist_eq] using hz)
end TF44.Rellich
