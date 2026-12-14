import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomUnclip

/-! The bounded kernel of the two bottom rows, with no continuity assumption
on the compactly supported weights. -/
noncomputable section
open MeasureTheory ComplexConjugate
namespace Dwork.Tau.Mean.Geom

abbrev JPoint := (ℝ × ℝ) × ℝ

def JFn (β₁ β₂ : Beta) (v : ℝ) (t : JPoint) : ℂ :=
  β₁ (t.1.1,t.2) * conj (β₂ (t.1.2,t.2-v/(t.1.1*t.1.2)))

variable {β₁ β₂ : Beta} (h₁ : GoodBeta β₁) (h₂ : GoodBeta β₂)
include h₁ h₂

theorem J_integrable (v : ℝ) : Integrable (JFn β₁ β₂ v) := by
  have hi := mixed_integrable h₁ h₂ (φ₁ := fun _ => 1) (φ₂ := fun _ => 1)
    measurable_const measurable_const ⟨1, by simp⟩ v (fun _ _ => 0) (fun _ _ => 0)
    measurable_const measurable_const
  have he : JFn β₁ β₂ v = mixedFn β₁ β₂ (fun _ => 1) (fun _ => 1) v
      (fun _ _ => 0) (fun _ _ => 0) := by
    funext t
    simp [JFn,mixedFn]
  rw [he]
  exact hi

theorem J_eq_integral (v : ℝ) : J β₁ β₂ v = ∫ t, JFn β₁ β₂ v t := by
  have hi : Integrable (JFn β₁ β₂ v) ((volume : Measure (ℝ × ℝ)).prod volume) :=
    J_integrable h₁ h₂ v
  have h' : Integrable (fun p => ∫ y : ℝ, JFn β₁ β₂ v (p,y))
      ((volume : Measure ℝ).prod volume) := hi.integral_prod_left
  exact ((integral_prod _ hi).trans (integral_prod _ h')).symm

theorem norm_J_mul_le (v : ℝ) (G : ℝ → ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ u u' : ℝ, 1/8 ≤ u → u ≤ 8 → 1/8 ≤ u' → u' ≤ 8 → ‖G u u'‖ ≤ K) :
    ‖∫ t : JPoint, JFn β₁ β₂ v t * G t.1.1 t.1.2‖ ≤ 200000 * K := by
  let S : Set JPoint :=
    (Set.Icc (1/8:ℝ) 8 ×ˢ Set.Icc (1/8:ℝ) 8) ×ˢ Set.Icc (-1000:ℝ) 1000
  have hc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hm : volume.real S ≤ 200000 := by
    unfold S
    rw [Measure.volume_eq_prod, measureReal_prod_prod,
      Measure.volume_eq_prod, measureReal_prod_prod]
    norm_num [Real.volume_real_Icc]
  have hs : ∀ t ∉ S, JFn β₁ β₂ v t * G t.1.1 t.1.2 = 0 := by
    rintro ⟨⟨u,u'⟩,y⟩ hout
    by_contra hw
    have h := left_ne_zero_of_mul hw
    unfold JFn at h
    obtain ⟨hu,hu',hy⟩ := h₁.support _ (left_ne_zero_of_mul h)
    obtain ⟨hb₁,hb₂,_⟩ := h₂.support _ (fun he =>
      (right_ne_zero_of_mul h) (by rw [he, map_zero]))
    exact hout ⟨⟨⟨hu,hu'⟩,hb₁,hb₂⟩,abs_le.mp hy⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine (norm_setIntegral_le_of_norm_le_const (C := K) hc.measure_lt_top ?_).trans ?_
  · intro t ht
    simp only [JFn, norm_mul, RCLike.norm_conj]
    have hk := hb t.1.1 t.1.2 ht.1.1.1 ht.1.1.2 ht.1.2.1 ht.1.2.2
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (h₁.bound _) (h₂.bound _) (norm_nonneg _) zero_le_one) (norm_nonneg _))
    simpa only [one_mul] using hk
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hm hK

theorem norm_J_le (v : ℝ) : ‖J β₁ β₂ v‖ ≤ 200000 := by
  rw [J_eq_integral h₁ h₂]
  simpa only [mul_one] using norm_J_mul_le h₁ h₂ v (fun _ _ => 1) zero_le_one
    (by intros; simp)

theorem J_eq_zero {v : ℝ} (hv : 200000 < |v|) : J β₁ β₂ v = 0 := by
  simpa only [mixed, map_one, mul_one, J] using
    mixed_eq_zero h₁ h₂ (fun _ => 1) (fun _ => 1) hv (fun _ _ => 0) (fun _ _ => 0)

theorem norm_mixed_sum_sub_le {ι : Type*} (s : Finset ι)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (v : ℝ) (x x' : ι → ℝ → ℝ → ℝ)
    (hx : ∀ i, Measurable (Function.uncurry (x i)))
    (hx' : ∀ i, Measurable (Function.uncurry (x' i)))
    (z : ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ u u' : ℝ, 1/8 ≤ u → u ≤ 8 → 1/8 ≤ u' → u' ≤ 8 →
      ‖(∑ i ∈ s, φ₁ (x i u u') * conj (φ₂ (x' i u u'))) - z‖ ≤ K) :
    ‖(∑ i ∈ s, mixed β₁ β₂ φ₁ φ₂ v (x i) (x' i)) - z * J β₁ β₂ v‖ ≤ 200000 * K := by
  let F := fun i => mixedFn β₁ β₂ φ₁ φ₂ v (x i) (x' i)
  have hi (i : ι) : Integrable (F i) :=
    mixed_integrable h₁ h₂ hf₁ hf₂ hI v _ _ (hx i) (hx' i)
  have he (i : ι) : mixed β₁ β₂ φ₁ φ₂ v (x i) (x' i) = ∫ t, F i t :=
    mixed_eq_integral (hi i)
  simp_rw [he]
  rw [← integral_finsetSum s (fun i _ => hi i), J_eq_integral h₁ h₂,
    ← integral_const_mul, ← integral_sub (integrable_finsetSum _ (fun i _ => hi i))
      ((J_integrable h₁ h₂ v).const_mul z)]
  refine le_trans (le_of_eq ?_) (norm_J_mul_le h₁ h₂ v
    (fun u u' => (∑ i ∈ s, φ₁ (x i u u') * conj (φ₂ (x' i u u'))) - z) hK hb)
  apply congrArg norm
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_sub, Finset.mul_sum, mul_comm _ z]
  rfl

end Dwork.Tau.Mean.Geom
