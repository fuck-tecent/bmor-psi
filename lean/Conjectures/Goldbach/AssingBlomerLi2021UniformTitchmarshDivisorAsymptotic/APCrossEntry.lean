import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntryMixed

/-! Splitting the signed-modulus oscillation from the dependence on heights.
Integral rearrangements use GeomUnclip and GeomExtra of Goldbach-Proofs
contributors, task 2711 (Apache-2.0). -/
noncomputable section
open Dwork.Tau.Mean.Geom MeasureTheory Finset
open scoped Classical ComplexConjugate

namespace TDAP.Geo

private theorem profile_ready {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (T Y : ℝ) (l n : ℤ) (z : ℝ) :
    Integrable (mixedFn β₁ β₂ expo expo z (fun u u' => -(l:ℝ)*u'/(T*z*u))
      (fun u u' => (n:ℝ)*u/(Y*z*u'))) :=
  mixed_integrable hb₁ hb₂ expo_continuous.measurable expo_continuous.measurable
    ⟨1, fun x => ⟨(norm_expo x).le,(norm_expo x).le⟩⟩ _ _ _
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)

theorem profile_integrable {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (T Y : ℝ) (l n : ℤ) (z : ℝ) :
    Integrable (fun t : (ℝ × ℝ) × ℝ =>
      β₁ (t.1.1,t.2) * conj (β₂ (t.1.2,t.2-z/(t.1.1*t.1.2))) *
        expo (-(l:ℝ)*t.1.2/(T*z*t.1.1) - (n:ℝ)*t.1.1/(Y*z*t.1.2))) := by
  simp only [expo_sub]
  exact profile_ready hb₁ hb₂ T Y l n z

theorem profile_eq_integral {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (T Y : ℝ) (l n : ℤ) (z : ℝ) :
    profile β₁ β₂ T Y l n z =
      ∫ t : (ℝ × ℝ) × ℝ, β₁ (t.1.1,t.2) * conj (β₂ (t.1.2,t.2-z/(t.1.1*t.1.2))) *
        expo (-(l:ℝ)*t.1.2/(T*z*t.1.1) - (n:ℝ)*t.1.1/(Y*z*t.1.2)) := by
  simpa only [profile, mixed, mixedFn, expo_sub] using
    mixed_eq_integral (profile_ready hb₁ hb₂ T Y l n z)

theorem mode_measurable (l : ℤ) : Measurable (fun x : ℝ => expo (-(l:ℝ)*x)) :=
  expo_continuous.measurable.comp (measurable_const.mul measurable_id)

theorem mode_periodic (l : ℤ) : Function.Periodic (fun x : ℝ => expo (-(l:ℝ)*x)) 1 := by
  intro x
  simp only [mul_add, mul_one, expo_add, ← Int.cast_neg, expo_integer]

theorem mode_trig_bound (l : ℤ) (S : Finset ℤ) (b : ℤ → ℂ) :
    ∃ K : ℝ, ∀ x, ‖expo (-(l:ℝ)*x)‖ ≤ K ∧ ‖trig S b x‖ ≤ K :=
  ⟨max 1 (∑ n ∈ S, ‖b n‖), fun x =>
    ⟨(norm_expo _).trans_le (le_max_left _ _), (trig_bound S b x).trans (le_max_right _ _)⟩⟩

private theorem split_wave (R : ℕ) (C T Y : ℝ) (l n c : ℤ) (d : ℕ) (u u' : ℝ) :
    expo (-(l:ℝ) * liftX C T c d u u') * conj (expo (-(n:ℝ) * liftY R C Y c d u u')) =
      expo (((l:ℝ) * d + (n:ℝ) * ((d*R).gcdA c.natAbs : ℝ)) / c) *
      expo (-(l:ℝ)*u'/(T*((c:ℝ)/C)*u) - (n:ℝ)*u/(Y*((c:ℝ)/C)*u')) := by
  rw [← expo_sub, ← expo_add]
  congr 1
  unfold liftX liftY
  ring

private theorem split_mixed (R : ℕ) (C T Y : ℝ)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (l : ℤ) (S : Finset ℤ) (b : ℤ → ℂ) (c : ℤ) (d : ℕ) :
    mixed β₁ β₂ (fun x => expo (-(l:ℝ)*x)) (trig S b) ((c:ℝ)/C)
        (liftX C T c d) (liftY R C Y c d) =
      ∑ n ∈ S, conj (b n) *
        expo (((l:ℝ) * d + (n:ℝ) * ((d*R).gcdA c.natAbs : ℝ)) / c) *
        profile β₁ β₂ T Y l n ((c:ℝ)/C) := by
  have hi := mixed_integrable hb₁ hb₂ (mode_measurable l) (trig_continuous S b).measurable
    (mode_trig_bound l S b) ((c:ℝ)/C) (liftX C T c d) (liftY R C Y c d)
    (by unfold Function.uncurry liftX; fun_prop)
    (by unfold Function.uncurry liftY; fun_prop)
  rw [mixed_eq_integral hi]
  simp_rw [profile_eq_integral hb₁ hb₂, ← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with t
    simp only [mixedFn, trig, map_sum, map_mul, mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    rw [mul_left_comm _ (conj (b n)) _, split_wave]
    ring
  · intro n _
    exact (profile_integrable hb₁ hb₂ T Y l n ((c:ℝ)/C)).const_mul _

theorem cross_entry {R : ℕ} (hR : 2 ≤ R) (s H : ℕ) (A : ZMod H → Prop)
    {T Y C : ℝ} (hT : 0 < T) (hY : 0 < Y) (hC : 0 < C)
    (he : Real.sqrt T * Real.sqrt Y = Real.sqrt R * C)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (l : ℤ) (S : Finset ℤ) (b : ℤ → ℂ)
    (hs : Summable (fun t : Triple R => if selected s H A t then
      corr (seed T (fun x => expo (-(l:ℝ)*x)) β₁) (seed Y (trig S b) β₂) (W hR t)
      else 0)) :
    (∑' t : Triple R, if selected s H A t then
      corr (seed T (fun x => expo (-(l:ℝ)*x)) β₁) (seed Y (trig S b) β₂) (W hR t)
      else 0) =
      ∑ c ∈ crossSet R s H A C, ((C / |(c:ℝ)|:ℝ):ℂ) *
        ∑ n ∈ S, conj (b n) * K R l n c * profile β₁ β₂ T Y l n ((c:ℝ)/C) := by
  rw [cross_tsum hR s H A hT hY hC he hb₁ hb₂ (mode_measurable l)
    (trig_continuous S b).measurable (mode_trig_bound l S b)
    (mode_periodic l) (trig_periodic S b) hs]
  refine sum_congr rfl (fun c _ => congrArg (_ * ·) ?_)
  simp_rw [split_mixed R C T Y hb₁ hb₂]
  rw [sum_comm]
  refine sum_congr rfl (fun n _ => ?_)
  rw [K, Finset.mul_sum, Finset.sum_mul]

end TDAP.Geo
