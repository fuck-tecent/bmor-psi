import Conjectures.Tfc.Tf082SmoothTests.Estimates
import Conjectures.Tfc.Tf004.OriginalSupport

/- The two-moment gauge is that of Tf027.AlphaZeroQuotient. We transfer
   both moments and the common interaction to the density variable. -/
open MeasureTheory TF082Q TfcTf000
open TfcTf000.AlphaZero
namespace TF080
noncomputable section

def normF (e t : ℝ) (u : X → ℝ) :=
  absPow (params e t).p (normalizedProfile (params e t) u)

variable {e t : ℝ} {u v : X → ℝ}

theorem norm_adm (hu : IsGroundState (params e t) u) :
    AdmissibleFunction (params e t) (normalizedProfile (params e t) u) :=
  normalizedProfile_admissible hu.isAdmissible hu.isPohozaevCompetitor.1
    hu.isPohozaevCompetitor.2.1

theorem norm_moments (_he : 0 < e) (he' : e < 1) (_ht : 0 < t)
    (hu : IsGroundState (params e t) u) :
    (∫ x, |normF e t u x|^(2-e)) = 1 ∧ (∫ x, |normF e t u x|^(2+t*e)) = 1 ∧
    interact (e^2) (normF e t u) = TF082Q.quotient e t (normF e t u) ∧
    interact (e^2) (normF e t u) = AlphaZero.quotient (params e t) u := by
  have ha := hu.isAdmissible
  have hi := hu.isPohozaevCompetitor.1
  have hn := hu.isPohozaevCompetitor.2.1
  obtain ⟨hm,hq⟩ := pow_moments (t:=t) he' (normalizedProfile (params e t) u)
  have hm' := hm.trans (normalizedProfile_massL2 ha hi hn)
  have hq' := hq.trans (normalizedProfile_localLq ha hi hn)
  refine ⟨hm',hq',?_,(interact_abs e t _).trans (normalizedProfile_interaction_eq_quotient ha hi hn)⟩
  change (∫ x, |normF e t u x|^(2-e)) = 1 at hm'
  change (∫ x, |normF e t u x|^(2+t*e)) = 1 at hq'
  rw [TF082Q.quotient,hm',hq',Real.one_rpow,Real.one_rpow,mul_one,div_one]

theorem norm_common (he : 0 < e) (he' : e < 1) (ht : 0 < t)
    (hu : IsGroundState (params e t) u) (hv : IsGroundState (params e t) v) :
    interact (e^2) (normF e t u) = interact (e^2) (normF e t v) := by
  rw [(norm_moments he he' ht hu).2.2.2,(norm_moments he he' ht hv).2.2.2]
  unfold AlphaZero.quotient momentProduct
  rw [hu.common_interaction hv,hu.common_massL2 hv,hu.common_localLq hv]

theorem norm_inj (hu : IsGroundState (params e t) u) (hv : IsGroundState (params e t) v)
    (h : normF e t u =ᵐ[volume] normF e t v) : u =ᵐ[volume] v := by
  have hp := hu.isAdmissible
  have hc := normalizingAmplitude_pos hp hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have hr := normalizingRadius_pos hp hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have ac : normalizingAmplitude (params e t) v = normalizingAmplitude (params e t) u := by
    unfold normalizingAmplitude
    rw [hu.common_massL2 hv,hu.common_localLq hv]
  have ar : normalizingRadius (params e t) v = normalizingRadius (params e t) u := by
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
end TF080
