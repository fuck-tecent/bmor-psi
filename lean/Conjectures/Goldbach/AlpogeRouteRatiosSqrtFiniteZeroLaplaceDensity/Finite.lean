import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity.Basic
namespace ZeroLaplace
open Complex Set MeasureTheory Finset
open scoped Classical
noncomputable section
def zeros (S : Finset ℝ) (m : ℝ → ℕ) (u : ℝ) : ℂ := ∑ γ ∈ S, (m γ:ℂ)*wave γ u
def total (S : Finset ℝ) (m : ℝ → ℕ) : ℝ := ∑ γ ∈ S, (m γ:ℝ)
def osc (S : Finset ℝ) (m : ℝ → ℕ) (η u : ℝ) : ℂ := (gap η u:ℂ)*zeros S m u
def invDiff (η y γ : ℝ) : ℂ :=
  ((η:ℂ)+((y-γ:ℝ):ℂ)*I)⁻¹ - ((5/2:ℂ)+((y-γ:ℝ):ℂ)*I)⁻¹

lemma osc_norm (S : Finset ℝ) (m : ℝ → ℕ) {η u : ℝ} (he : η≤5/2) (hu : 0≤u) :
    ‖osc S m η u‖ ≤ total S m * Real.exp (-η*u) := by
  have hgap0 : 0 ≤ gap η u := sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr he) hu]))
  have hgap : gap η u ≤ Real.exp (-η*u) := sub_le_self _ (Real.exp_nonneg _)
  have hZ : ‖zeros S m u‖ ≤ total S m := by
    apply (norm_sum_le _ _).trans_eq
    simp only [total,norm_mul,wave_norm,mul_one,Complex.norm_natCast]
  rw [osc,norm_mul,Complex.norm_of_nonneg hgap0,mul_comm (gap η u)]
  exact mul_le_mul hZ hgap hgap0 (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))

lemma osc_intg (S : Finset ℝ) (m : ℝ → ℕ) {η : ℝ} (he : 0<η) (he' : η≤5/2) :
    IntegrableOn (osc S m η) (Ioi 0) := by
  have hm : Measurable (osc S m η) := by unfold osc zeros gap wave; fun_prop
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr he) 0).const_mul (total S m)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
  exact osc_norm S m he' (le_of_lt hu)

lemma osc_L1 (S : Finset ℝ) (m : ℝ → ℕ) {η : ℝ} (he : 0<η) (he' : η≤5/2) :
    (∫ u in Ioi (0:ℝ), ‖osc S m η u‖) ≤ total S m/η := by
  calc
    _ ≤ ∫ u in Ioi (0:ℝ), total S m * Real.exp (-η*u) :=
      setIntegral_mono_on (osc_intg S m he he').norm
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr he) 0).const_mul _) measurableSet_Ioi
        (fun u hu => osc_norm S m he' (le_of_lt hu))
    _ = _ := by rw [integral_const_mul,real_int he]; ring

lemma osc_fourier (S : Finset ℝ) (m : ℝ → ℕ) {η : ℝ} (he : 0<η) (y : ℝ) :
    (∫ u in Ioi (0:ℝ), phase y u * osc S m η u) = ∑ γ ∈ S, (m γ:ℂ)*invDiff η y γ := by
  let f (γ u : ℝ) := (m γ:ℂ)*(kernel η (y-γ) u-kernel (5/2) (y-γ) u)
  have hf (γ : ℝ) : IntegrableOn (f γ) (Ioi 0) :=
    ((kernel_intg he _).sub (kernel_intg (by norm_num) _)).const_mul _
  have hE (u : ℝ) : phase y u * osc S m η u = ∑ γ ∈ S, f γ u := by
    simp only [osc,zeros,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    dsimp only [f]
    rw [← phase_damp,← phase_damp, ← phase_wave]
    simp only [gap,Complex.ofReal_sub]
    ring
  simp_rw [hE]
  rw [integral_finsetSum S (fun γ _ => hf γ)]
  apply Finset.sum_congr rfl
  intro γ _
  dsimp only [f]
  rw [integral_const_mul,integral_sub (kernel_intg he _) (kernel_intg (by norm_num) _),kernel_int he,kernel_int (by norm_num)]
  simp [invDiff]

end
end ZeroLaplace
