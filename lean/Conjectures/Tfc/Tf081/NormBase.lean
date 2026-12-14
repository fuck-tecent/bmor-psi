import Conjectures.Tfc.Tf081.Ground
import Conjectures.Tfc.Tf004.OriginalSupport

/- The two-moment gauge is that of Tf027.AlphaZeroQuotient. We transfer
   both moments and the common interaction to the density variable. -/
open MeasureTheory TF082Q TfcTf000
open TfcTf000.AlphaZero
/- Two-moment normalization, extending the argument of Tf080 to variable k. -/
namespace TF081
noncomputable section

def normF (k e t : ℝ) (u : X → ℝ) :=
  absPow (params k e t).p (normalizedProfile (params k e t) u)

variable {k e t : ℝ} {u v : X → ℝ}

theorem norm_adm (hu : IsGroundState (params k e t) u) :
    AdmissibleFunction (params k e t) (normalizedProfile (params k e t) u) :=
  normalizedProfile_admissible hu.isAdmissible hu.isPohozaevCompetitor.1
    hu.isPohozaevCompetitor.2.1

theorem norm_moments (_hk : 1/2 ≤ k) (_hk' : k ≤ 2) (_he : 0 < e) (he' : e < 1/2) (_ht : 0 < t)
    (hu : IsGroundState (params k e t) u) :
    (∫ x, |normF k e t u x|^(2-e)) = 1 ∧ (∫ x, |normF k e t u x|^(2+t*e)) = 1 ∧
    interact (k*e^2) (normF k e t u) = TF081.quotient k e t (normF k e t u) ∧
    interact (k*e^2) (normF k e t u) = AlphaZero.quotient (params k e t) u := by
  have ha := hu.isAdmissible
  have hi := hu.isPohozaevCompetitor.1
  have hn := hu.isPohozaevCompetitor.2.1
  obtain ⟨hm,hq⟩ := pow_moments (k:=k) (t:=t) he' (normalizedProfile (params k e t) u)
  have hm' := hm.trans (normalizedProfile_massL2 ha hi hn)
  have hq' := hq.trans (normalizedProfile_localLq ha hi hn)
  refine ⟨hm',hq',?_,(interact_abs k e t _).trans (normalizedProfile_interaction_eq_quotient ha hi hn)⟩
  change (∫ x, |normF k e t u x|^(2-e)) = 1 at hm'
  change (∫ x, |normF k e t u x|^(2+t*e)) = 1 at hq'
  rw [TF081.quotient,hm',hq',Real.one_rpow,Real.one_rpow,mul_one,div_one]

theorem norm_common (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    (hu : IsGroundState (params k e t) u) (hv : IsGroundState (params k e t) v) :
    interact (k*e^2) (normF k e t u) = interact (k*e^2) (normF k e t v) := by
  rw [(norm_moments hk hk' he he' ht hu).2.2.2,(norm_moments hk hk' he he' ht hv).2.2.2]
  unfold AlphaZero.quotient momentProduct
  rw [hu.common_interaction hv,hu.common_massL2 hv,hu.common_localLq hv]

theorem norm_inj (hu : IsGroundState (params k e t) u) (hv : IsGroundState (params k e t) v)
    (h : normF k e t u =ᵐ[volume] normF k e t v) : u =ᵐ[volume] v := by
  have hp := hu.isAdmissible
  have hc := normalizingAmplitude_pos hp hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have hr := normalizingRadius_pos hp hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have ac : normalizingAmplitude (params k e t) v = normalizingAmplitude (params k e t) u := by
    unfold normalizingAmplitude
    rw [hu.common_massL2 hv,hu.common_localLq hv]
  have ar : normalizingRadius (params k e t) v = normalizingRadius (params k e t) u := by
    unfold normalizingRadius
    rw [ac,hu.common_massL2 hv]
  have h1 : ∀ᵐ x ∂volume, 0 ≤ u x := hu.isSolution.2.1
  have h2 : ∀ᵐ x ∂volume, 0 ≤ v x := hv.isSolution.2.1
  have h' := (Measure.quasiMeasurePreserving_smul (volume : Measure X) (inv_ne_zero hr.ne')).ae h
  filter_upwards [h1,h2,h'] with x hx hy hz
  simp only [normF,absPow,normalizedProfile_apply,ar,ac,smul_inv_smul₀ hr.ne',
    abs_of_nonneg (mul_nonneg hc.le hx),abs_of_nonneg (mul_nonneg hc.le hy)] at hz
  exact mul_left_cancel₀ hc.ne' ((Real.rpow_left_inj (mul_nonneg hc.le hx)
    (mul_nonneg hc.le hy) hp.p_pos.ne').mp hz)

end
end TF081
