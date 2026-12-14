import Conjectures.Tfc.Tf081.NormScalar

open MeasureTheory TF082Q TfcTf000
open TfcTf000.AlphaZero
/- Two-moment normalization, extending the argument of Tf080 to variable k. -/
namespace TF081
noncomputable section
variable {k e t : ℝ} {u : X → ℝ}

lemma norm_radial (he' : e<1/2) (hu : IsGroundState (params k e t) u)
    (wu : RadialBoundary.WeakRadialWitness u) :
    ∃ fr : ℝ → ℝ, AntitoneOn fr (Set.Ioi 0) ∧ (∀ r, 0<r → 0<fr r) ∧
      ∀ᵐ x ∂volume, normF k e t u x = fr ‖x‖ := by
  let a := params k e t
  let c := normalizingAmplitude a u
  let r := normalizingRadius a u
  have hc : 0<c := normalizingAmplitude_pos hu.isAdmissible hu.isPohozaevCompetitor.1
    hu.isPohozaevCompetitor.2.1
  have hr : 0<r := normalizingRadius_pos hu.isAdmissible hu.isPohozaevCompetitor.1
    hu.isPohozaevCompetitor.2.1
  have hp : a.p < 2 :=
    (div_lt_iff₀ (show 0 < 2-e by linarith)).mpr (by linarith)
  refine ⟨fun s => (c * wu.radial (r*s))^a.p,?_,?_,?_⟩
  · intro s hs t' ht hst
    exact Real.rpow_le_rpow (mul_nonneg hc.le (wu.nonnegative _ (mul_pos hr ht)))
      (mul_le_mul_of_nonneg_left (wu.antitone (mul_pos hr hs) (mul_pos hr ht)
        (mul_le_mul_of_nonneg_left hst hr.le)) hc.le) hu.isAdmissible.p_pos.le
  · intro s hs
    exact Real.rpow_pos_of_pos (mul_pos hc
      (OriginalPositiveInverse.ground_radial_positive_p_lt_two wu hu hp _ (mul_pos hr hs))) _
  · have hw := (Measure.quasiMeasurePreserving_smul (volume : Measure X) hr.ne').ae wu.ae_eq
    filter_upwards [hw,(volume : Measure X).ae_ne (0:X)] with x hx hx'
    change u (r • x) = wu.radial ‖r • x‖ at hx
    rw [norm_smul,Real.norm_of_nonneg hr.le] at hx
    rw [normF,absPow,normalizedProfile_apply]
    change |c * u (r • x)|^a.p = _
    rw [hx,abs_of_nonneg (mul_nonneg hc.le (wu.nonnegative _
      (mul_pos hr (norm_pos_iff.mpr hx'))))]

lemma raw_law {a : Parameters} {w : Profile a.N}
    (hw : IsGroundState a w) (rwit : RadialBoundary.WeakRadialWitness w) (hp : a.p < 2) :
    ∀ᵐ y ∂lebesgue a.N, 0 < w y ∧ potential a w y * |w y|^a.p = |w y|^2 + |w y|^a.q := by
  filter_upwards [OriginalPositiveInverse.ground_positiveAE_p_lt_two rwit hw hp,
    hw.isSolution.interaction_integrand_eq_local hw.isAdmissible] with y hy hz
  exact ⟨hy,hz⟩

set_option maxHeartbeats 350000 in
lemma norm_law (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e<1/2) (ht : 0<t) (hu : IsGroundState (params k e t) u)
    (wu : RadialBoundary.WeakRadialWitness u) :
    ∀ᵐ x : X ∂volume, potential (params k e t) (normalizedProfile (params k e t) u) x =
      interact (k*e^2) (normF k e t u)*Phi k e t (normF k e t u x) := by
  let a := params k e t
  let r := normalizingRadius a u
  have ha := hu.isAdmissible
  have hi := hu.isPohozaevCompetitor.1
  have hn := hu.isPohozaevCompetitor.2.1
  have hc := normalizingAmplitude_pos ha hi hn
  have hr : 0<r := normalizingRadius_pos ha hi hn
  have hp : a.p < 2 :=
    (div_lt_iff₀ (show 0 < 2-e by linarith)).mpr (by linarith)
  have hraw := raw_law (a:=params k e t) (w:=u) hu wu hp
  unfold lebesgue at hraw
  have hw := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space (params k e t).N)) hr.ne').ae hraw
  obtain ⟨ha1,ha2⟩ := weights_id hk hk' he he' ht hu
  obtain ⟨hrb,hC⟩ := radius_id hu
  filter_upwards [hw] with x hz
  obtain ⟨hx', hx⟩ := hz
  rw [normF,interact_abs,absPow,normalizedProfile_apply,abs_mul,abs_of_pos hc]
  unfold normalizedProfile
  rw [P2Mass.potential_amplitude _ _ hc.le,potential_dilate _ _ (inv_pos.mpr hr),inv_inv]
  have hpe : a.p*(2-e)=2 := div_mul_cancel₀ _ (show 2-e ≠ 0 by linarith)
  have hz' : 0 < |u (r • x)| := abs_pos.mpr (ne_of_gt hx')
  have hV : potential a u (r • x) * |u (r • x)|^a.p =
      |u (r • x)|^2 + |u (r • x)|^a.q := hx
  have hs := scaledLaw hz' hc (pow_pos hr a.N) (show a.p*(2+t*e)=a.q by rfl)
    hpe hC (normalizingRadius_root ha hi hn) hrb ha1 ha2 hV
  exact hs

end
end TF081
