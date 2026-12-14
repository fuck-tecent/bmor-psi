import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFubini
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMixed

/-! A single orbital integral in the two bottom-row coordinates.
In these coordinates the Haar density cancels the varying Jacobian. -/
noncomputable section
open MeasureTheory Set ComplexConjugate
namespace Dwork.Tau.Mean.Geom

private theorem ae_real_ne_zero : ∀ᵐ x : ℝ, x ≠ 0 := by
  rw [ae_iff]
  simp

private theorem integral_order {G : Point → ℂ} (hG : Integrable G μ) :
    (∫ w, G w ∂μ) = ∫ u : ℝ, ((|u| : ℝ) : ℂ) * ∫ x : ℝ, ∫ y : ℝ, G (u,y,x) := by
  rw [integral_μ_triple hG]
  apply integral_congr_ae
  filter_upwards [(integrable_μ_iff.mp hG).prod_right_ae] with u hu
  rw [Measure.volume_eq_prod] at hu
  rw [integral_integral_swap (f := fun (y x : ℝ) => |u| • G (u,y,x)) hu]
  simp only [Complex.real_smul, integral_const_mul]

private theorem integral_affine (F : ℝ → ℂ) (s t : ℝ) (ht : t ≠ 0) :
    (∫ x : ℝ, F x) = ((|t| : ℝ) : ℂ) * ∫ y : ℝ, F (s + t * y) := by
  rw [Measure.integral_comp_mul_left (fun x => F (s+x)) t,
    integral_add_left_eq_self F s, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr ht), Complex.ofReal_one, one_mul]

theorem integral_entry_params {G : Point → ℂ} (hG : Integrable G μ)
    {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : c ≠ 0) (d : ℝ) :
    (∫ w, G w ∂μ) = ((A * B / |c| : ℝ) : ℂ) *
      ∫ u : ℝ, ∫ u' : ℝ, ∫ y : ℝ, G (A*u,y,-d/c+B*u'/(A*c*u)) := by
  rw [integral_order hG,
    integral_affine (fun t => ((|t| : ℝ) : ℂ) * ∫ x : ℝ, ∫ y : ℝ, G (t,y,x)) 0 A hA.ne',
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_real_ne_zero] with u hu
  rw [zero_add, integral_affine (fun x => ∫ y : ℝ, G (A*u,y,x)) (-d/c) (B/(A*c*u))
    (by exact div_ne_zero hB.ne' (mul_ne_zero (mul_ne_zero hA.ne' hc) hu))]
  simp only [div_mul_eq_mul_div]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hB]
  have hac := abs_ne_zero.mpr hc
  have hau := abs_ne_zero.mpr hu
  field_simp

theorem seed_clip (T : ℝ) (φ : ℝ → ℂ) (β : Beta) (w : Point) :
    seed T φ β w = clip φ w.2.2 * β (w.1 / Real.sqrt T,w.2.1) := by
  unfold seed clip
  split <;> simp

private theorem seed_meas {φ : ℝ → ℂ} (hφ : Measurable φ)
    {β : Beta} (hβ : GoodBeta β) (T : ℝ) : Measurable (seed T φ β) := by
  simp_rw [funext (seed_clip T φ β)]
  exact ((clip_measurable hφ).comp (by fun_prop : Measurable (fun p : Point => p.2.2))).mul
    (hβ.measurable.comp (by fun_prop))

private theorem seed_le {φ : ℝ → ℂ} {K : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ K)
    {β : Beta} (hβ : GoodBeta β) (T : ℝ) (w : Point) : ‖seed T φ β w‖ ≤ K := by
  rw [seed_clip, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hβ.bound _)).trans
    ((norm_clip_le φ _).trans (hφ _))

theorem entry_integrable {T₁ T₂ : ℝ} (h₁ : 0 < T₁)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (g : SL) :
    Integrable (fun w => seed T₁ φ₁ β₁ w * conj (seed T₂ φ₂ β₂ (act g w))) μ := by
  obtain ⟨K,hK⟩ := hI
  have hK0 := (norm_nonneg _).trans (hK 0).1
  have hA := Real.sqrt_pos.mpr h₁
  let E : Set Point := Icc 0 (8*Real.sqrt T₁) ×ˢ Icc (-1000) 1000 ×ˢ Icc 0 1
  have hEc : IsCompact E := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hEs : ∀ w, seed T₁ φ₁ β₁ w ≠ 0 → w ∈ E := by
    intro w hw
    unfold seed at hw
    split at hw
    · rename_i hx
      have hh := hb₁.support _ (right_ne_zero_of_mul hw)
      have hh₀ := (le_div_iff₀ hA).mp hh.1
      exact ⟨⟨(le_trans (by positivity) hh₀), (div_le_iff₀ hA).mp hh.2.1⟩,
        abs_le.mp hh.2.2, hx.1, hx.2.le⟩
    · contradiction
  apply integrable_μ_iff.mpr
  apply (integrableOn_iff_integrable_of_support_subset (s := E) ?_).mp
  · refine IntegrableOn.of_bound hEc.measure_lt_top ?_ (8*Real.sqrt T₁ * (K*K)) ?_
    · have hs := seed_meas hf₁ hb₁ T₁
      have ht : Measurable (fun w => conj (seed T₂ φ₂ β₂ (act g w))) :=
        Complex.conjCLE.continuous.measurable.comp ((seed_meas hf₂ hb₂ T₂).comp (measurable_act g))
      exact (Measurable.smul (by fun_prop : Measurable (fun w : Point => |w.1|)) (hs.mul ht)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hEc.measurableSet] with w hw
      simp only [norm_smul, Real.norm_eq_abs, abs_abs, norm_mul, RCLike.norm_conj]
      have hu : |w.1| ≤ 8 * Real.sqrt T₁ := by rw [abs_of_nonneg hw.1.1]; exact hw.1.2
      exact mul_le_mul hu (mul_le_mul (seed_le (fun x => (hK x).1) hb₁ _ _)
        (seed_le (fun x => (hK x).2) hb₂ _ _) (by positivity) hK0)
        (by positivity) (by positivity)
  · intro w hw
    apply hEs
    intro h
    exact hw (by simp [h])

private theorem entry_coordinates (g : SL) (hc : g 1 0 ≠ 0)
    {A B u u' : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (y : ℝ) :
    act g (A*u,y,-g 1 1 / g 1 0 + B*u'/(A*g 1 0*u)) =
      (B*u', y - (g 1 0 / (A*B)) / (u*u'),
       g 0 0/g 1 0 - A*u/(B*g 1 0*u')) := by
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hdet
  let x := -g 1 1 / g 1 0 + B*u'/(A*g 1 0*u)
  have hw : g 1 0 * x + g 1 1 = B*u'/(A*u) := by
    dsimp [x]
    field_simp
    ring
  change act g (A*u,y,x) = _
  simp only [act, hw]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp
  · dsimp only
    congr 1
    field_simp
  · dsimp only
    dsimp [x]
    field_simp
    linear_combination - A * u * hdet

theorem entry_formula {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (g : SL) (hc : g 1 0 ≠ 0) :
    (∫ w, seed T₁ φ₁ β₁ w * conj (seed T₂ φ₂ β₂ (act g w)) ∂μ) =
      ((Real.sqrt T₁ * Real.sqrt T₂ / |g 1 0| : ℝ):ℂ) *
        mixed β₁ β₂ (clip φ₁) (clip φ₂) (g 1 0 / (Real.sqrt T₁ * Real.sqrt T₂))
          (fun u u' => -g 1 1 / g 1 0 + Real.sqrt T₂ * u' / (Real.sqrt T₁ * g 1 0 * u))
          (fun u u' => g 0 0 / g 1 0 - Real.sqrt T₁ * u / (Real.sqrt T₂ * g 1 0 * u')) := by
  have hA := Real.sqrt_pos.mpr h₁
  have hB := Real.sqrt_pos.mpr h₂
  rw [integral_entry_params (entry_integrable (T₂ := T₂) h₁ hb₁ hb₂ hf₁ hf₂ hI g) hA hB hc
    (g 1 1)]
  refine congrArg (fun w : ℂ => ((Real.sqrt T₁ * Real.sqrt T₂ / |g 1 0| : ℝ):ℂ) * w) ?_
  unfold mixed
  apply integral_congr_ae
  filter_upwards [ae_real_ne_zero] with u hu
  apply integral_congr_ae
  filter_upwards [ae_real_ne_zero] with u' hu'
  apply integral_congr_ae
  filter_upwards with y
  rw [entry_coordinates g hc hA hB hu hu' y]
  simp only [seed_clip, mul_div_cancel_left₀ _ hA.ne', mul_div_cancel_left₀ _ hB.ne', map_mul]
  ring

end Dwork.Tau.Mean.Geom
