import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEntry
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomChart
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomBump

/-! The diagonal contribution for two arbitrary heights. -/
noncomputable section
open MeasureTheory Set ComplexConjugate
namespace Dwork.Tau.Mean.Geom

theorem plain_fc_measurable (M : ℝ) : Measurable (fc M) :=
  Complex.continuous_ofReal.measurable.comp (f_measurable M)

theorem plain_fc_bound {M : ℝ} (hM : 32 ≤ M) (x : ℝ) : ‖fc M x‖ ≤ 2 := by
  rw [fc, Complex.norm_real, Real.norm_eq_abs]
  exact f_bound (by linarith) x

theorem plain_fc_periodic (M : ℝ) : Function.Periodic (fc M) 1 :=
  fun x => congrArg Complex.ofReal (f_periodic M x)

private theorem diag_slice {β₁ β₂ : Beta} (h₁ : GoodBeta β₁) (h₂ : GoodBeta β₂)
    {M : ℝ} (hM : 32 ≤ M) (T₁ T₂ u y : ℝ) :
    ‖∫ x : ℝ, seed T₁ (fc M) β₁ (u,y,x) * conj (seed T₂ (fc M) β₂ (u,y,x))‖ ≤ 200 / M := by
  let s := Ico (0:ℝ) 1
  have hs : MeasurableSet s := measurableSet_Ico
  have hb : IntegrableOn (fun x => |f M x| ^ 2) s :=
    (integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).mp ((f_continuous M).abs.pow 2).integrableOn_Icc
  refine (norm_integral_le_of_norm_le (hb.integrable_indicator hs) ?_).trans ?_
  · filter_upwards with x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, norm_mul, RCLike.norm_conj, sq]
      have hl : ‖seed T₁ (fc M) β₁ (u,y,x)‖ ≤ |f M x| :=
        (norm_seed_le h₁ T₁ (fc M) (u,y,x)).trans (by simp [fc])
      have hr : ‖seed T₂ (fc M) β₂ (u,y,x)‖ ≤ |f M x| :=
        (norm_seed_le h₂ T₂ (fc M) (u,y,x)).trans (by simp [fc])
      exact mul_le_mul hl hr (norm_nonneg _) (abs_nonneg _)
    · rw [indicator_of_notMem hx]
      have he : ¬(0 ≤ x ∧ x < 1) := hx
      simp [seed,he]
  · rw [integral_indicator hs]
    exact f_sq_integral hM

private theorem diag_y {β₁ β₂ : Beta} (h₁ : GoodBeta β₁) (h₂ : GoodBeta β₂)
    {M T₁ : ℝ} (hM : 32 ≤ M) (hT₁ : 0 < T₁) (T₂ u : ℝ) :
    ‖∫ y : ℝ, ∫ x : ℝ, seed T₁ (fc M) β₁ (u,y,x) *
      conj (seed T₂ (fc M) β₂ (u,y,x))‖ ≤ 200 / M * 2000 := by
  let s := Icc (-1000:ℝ) 1000
  have hh (y : ℝ) (hy : y ∉ s) (x : ℝ) : seed T₁ (fc M) β₁ (u,y,x) = 0 := by
    by_contra h
    exact hy (abs_le.mp (seed_support hT₁ h₁ h).2.2.1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
    (fun y hy => by simp only [hh y hy, zero_mul, integral_zero])]
  have hc : IsCompact s := isCompact_Icc
  refine (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    (fun y _ => diag_slice h₁ h₂ hM T₁ T₂ u y)).trans ?_
  norm_num [s, Real.volume_real_Icc]

private theorem diag_support {β₁ β₂ : Beta} (h₁ : GoodBeta β₁) (h₂ : GoodBeta β₂)
    {T₁ T₂ T : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT : T = Real.sqrt T₁ * Real.sqrt T₂)
    {φ : ℝ → ℂ} {u y x : ℝ} (hw : seed T₁ φ β₁ (u,y,x) * conj (seed T₂ φ β₂ (u,y,x)) ≠ 0) :
    u ∈ Icc 0 (8 * Real.sqrt T) := by
  obtain ⟨ha,hb,_⟩ := seed_support hT₁ h₁ (left_ne_zero_of_mul hw)
  obtain ⟨_,hc,_⟩ := seed_support hT₂ h₂ (φ := φ) (w := (u,y,x))
    (fun he => (right_ne_zero_of_mul hw) (by rw [he,map_zero]))
  have hu : 0 ≤ u := le_trans (by positivity) ha
  have h0 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨hu,(sq_le_sq₀ hu (by positivity)).mp ?_⟩
  rw [sq u, mul_pow, Real.sq_sqrt h0, hT]
  convert mul_le_mul hb hc hu (by positivity) using 1
  ring

theorem plain_diag {M T₁ T₂ T : ℝ} (hM : 32 ≤ M)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT : T = Real.sqrt T₁ * Real.sqrt T₂)
    {β₁ β₂ : Beta} (h₁ : GoodBeta β₁) (h₂ : GoodBeta β₂) :
    ‖((M/T:ℝ):ℂ) * ∫ w, seed T₁ (fc M) β₁ w * conj (seed T₂ (fc M) β₂ w) ∂μ‖ ≤ 10^20 := by
  have h0 : 0 < T := by rw [hT]; positivity
  have hM0 : 0 < M := by linarith
  have hi := entry_integrable (T₂ := T₂) hT₁ h₁ h₂ (plain_fc_measurable M)
    (plain_fc_measurable M) ⟨2,fun x => ⟨plain_fc_bound hM x,plain_fc_bound hM x⟩⟩ 1
  simp only [act_one] at hi
  let s := Icc 0 (8 * Real.sqrt T)
  have hc : IsCompact s := isCompact_Icc
  have he (u : ℝ) (hu : u ∉ s) (y x : ℝ) :
      seed T₁ (fc M) β₁ (u,y,x) * conj (seed T₂ (fc M) β₂ (u,y,x)) = 0 :=
    by_contra fun h => hu (diag_support h₁ h₂ hT₁ hT₂ hT h)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),integral_μ_eq _ hi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
      (fun u hu => by simp only [he u hu,mul_zero,integral_zero])]
  simp_rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const (C := 8 * Real.sqrt T * (200/M*2000))
      hc.measure_lt_top ?_) (by positivity : 0 ≤ M/T)).trans ?_
  · intro u hu
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs,abs_of_nonneg hu.1]
    exact mul_le_mul hu.2 (diag_y h₁ h₂ hM hT₁ T₂ u) (norm_nonneg _) (by positivity)
  · rw [show volume.real s = 8 * Real.sqrt T by
      unfold s
      rw [Real.volume_real_Icc, sub_zero,max_eq_left (by positivity)]]
    calc
      _ = 8^2 * (200:ℝ) * 2000 * (Real.sqrt T)^2 / T := by field_simp
      _ ≤ 10^20 := by rw [Real.sq_sqrt h0.le]; field_simp; norm_num

end Dwork.Tau.Mean.Geom
