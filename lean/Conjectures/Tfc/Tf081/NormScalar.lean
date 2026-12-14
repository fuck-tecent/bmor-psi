import Conjectures.Tfc.Tf081.NormBase
import Conjectures.Tfc.Tf081.PotBase

open MeasureTheory TF082Q TfcTf000
open TfcTf000.AlphaZero
/- Two-moment normalization, extending the argument of Tf080 to variable k. -/
namespace TF081
noncomputable section

lemma scaledLaw {z c p q k e t D C A B R w V : ℝ}
    (hz : 0 < z) (hc : 0 < c) (hr : 0 < R)
    (hpq : p*(2+t*e)=q) (hpe : p*(2-e)=2)
    (hC : C*R=c^p*c^p*w*D) (hra : R=c^2*A) (hrb : R=c^q*B)
    (h1 : D*c1 k e t=A) (h2 : D*c2 k e t=B) (hV : V*z^p=z^2+z^q) :
    c^p*(w*V)=C*Phi k e t ((c*z)^p) := by
  have hz' := mul_pos hc hz
  have hf := Real.rpow_pos_of_pos hz' p
  have id : Phi k e t ((c*z)^p)*((c*z)^p) =
      c1 k e t*(c^2*z^2)+c2 k e t*(c^q*z^q) := by
    rw [Phi,add_mul,mul_assoc,mul_assoc (c2 k e t),
        ← Real.rpow_add_one hf.ne',← Real.rpow_add_one hf.ne',
        show (1:ℝ)-e+1=2-e by ring,show (1:ℝ)+t*e+1=2+t*e by ring,
        ← Real.rpow_mul hz'.le,← Real.rpow_mul hz'.le,hpe,hpq,Real.rpow_two,
        mul_pow, Real.mul_rpow hc.le hz.le]
  apply mul_right_cancel₀ hf.ne'
  apply mul_right_cancel₀ hr.ne'
  rw [mul_assoc C,id]
  calc
    _ = c^p*c^p*w*(V*z^p)*R := by rw [Real.mul_rpow hc.le hz.le]; ring
    _ = c^p*c^p*w*(A*c^2*z^2 + B*c^q*z^q) := by
      rw [hV]
      linear_combination c^p*c^p*w*z^2 * hra + c^p*c^p*w*z^q * hrb
    _ = (c^p*c^p*w*D)*(c1 k e t*(c^2*z^2)+c2 k e t*(c^q*z^q)) := by rw [← h1,← h2]; ring
    _ = _ := by rw [← hC]; ring

private lemma weights {N α A B D p q : ℝ} (hN : 0<N) (hp : 0<p) (hq2 : 2<q)
    (hD : D=A+B) (hb : N*(A/2+B/q)=(N+α)*D/(2*p)) :
    D * (2*(N*(p-1)-α)/(N*(q-2))*(q/p)/2)=B := by
  have hq : 0 < q := by linarith
  have hpos : 0 < q-2 := by linarith
  rw [show A=D-B by linarith] at hb
  field_simp at hb ⊢
  linear_combination hb

lemma weights_id {k e t : ℝ} {u : X → ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e<1/2) (ht : 0<t)
    (hu : IsGroundState (params k e t) u) :
    interaction (params k e t) u*c1 k e t=massL2 u ∧
    interaction (params k e t) u*c2 k e t=localLq (params k e t).q u := by
  have ha := hu.isAdmissible
  have hn := hu.isSolution.nehari ha
  have h2 : interaction (params k e t) u*c2 k e t=localLq (params k e t).q u := by
    rw [c2, ← exponent_b hk hk' he he' ht, show 2+t*e=(params k e t).q/(params k e t).p from
      (eq_div_iff ha.p_pos.ne').mpr (mul_comm _ _)]
    exact weights ha.N_pos_real ha.p_pos ha.q_gt_two hn hu.isPohozaevCompetitor.cost_balance
  refine ⟨?_,h2⟩
  rw [show c1 k e t = 1 - c2 k e t by linarith [csum k e ht],mul_sub,mul_one,h2,hn]
  ring

lemma radius_id {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u) :
    normalizingRadius a u ^ a.N = normalizingAmplitude a u ^ a.q * localLq a.q u ∧
    interaction a (normalizedProfile a u) * normalizingRadius a u ^ a.N =
      normalizingAmplitude a u ^ a.p * normalizingAmplitude a u ^ a.p *
      (normalizingRadius a u)⁻¹ ^ a.alpha * interaction a u := by
  have ha := hu.isAdmissible
  have hi := hu.isPohozaevCompetitor.1
  have hn := hu.isPohozaevCompetitor.2.1
  have hc := normalizingAmplitude_pos ha hi hn
  have hr := normalizingRadius_pos ha hi hn
  constructor
  · have hB := P2Mass.localLq_pos hi ha.q_pos hn
    have hcq : normalizingAmplitude a u ^ a.q =
        massL2 u / localLq a.q u * normalizingAmplitude a u ^ 2 := by
      rw [← normalizingAmplitude_root ha hi hn,← Real.rpow_two,
          ← Real.rpow_add hc,sub_add_cancel]
    rw [normalizingRadius_root ha hi hn,hcq]
    field_simp
  · unfold normalizedProfile
    rw [interaction_amplitude _ _ hc,interaction_dilate _ _ (inv_pos.mpr hr),
      two_mul, Real.rpow_add hc, Real.rpow_add (inv_pos.mpr hr),Real.rpow_natCast,inv_pow]
    field_simp

end
end TF081
