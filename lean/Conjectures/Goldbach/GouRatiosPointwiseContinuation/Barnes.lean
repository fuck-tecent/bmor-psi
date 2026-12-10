import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BetaIoi
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GammaPairIntegrable
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinPairing
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinUniform
open scoped Topology
open Complex Set MeasureTheory
namespace GouBarnes
noncomputable section

def base (x:ℝ) : ℂ := (1+(x:ℂ))⁻¹
def twist (z:ℂ) (x:ℝ) : ℂ := (x:ℂ)^z*base x

theorem base_hasMellin {s:ℂ} (hs:0<s.re) (hs1:s.re<1) :
    HasMellin base s (Complex.Gamma s*Complex.Gamma (1-s)) := by
  have h1 : (fun x:ℝ=>(x:ℂ)^(s-1) • base x)=GouBetaIoi.integrand s 1 := by
    funext x
    simp [base,GouBetaIoi.integrand,Complex.cpow_neg_one]
  constructor
  · unfold MellinConvergent
    rw [h1]
    exact GouBetaIoi.beta_integrable hs hs1
  · unfold mellin
    rw [h1,GouBetaIoi.beta_eq_gamma hs hs1,Complex.Gamma_one,div_one]

theorem twist_hasMellin {z s:ℂ} (hs:0<(s+z).re) (hs1:(s+z).re<1) :
    HasMellin (twist z) s (Complex.Gamma (s+z)*Complex.Gamma (1-(s+z))) := by
  have hb:=base_hasMellin hs hs1
  constructor
  · exact MellinConvergent.cpow_smul.mpr hb.1
  · change mellin (fun x:ℝ=>(x:ℂ)^z • base x) s=_
    rw [mellin_cpow_smul,hb.2]

theorem twist_continuous {x:ℝ} (hx:0<x) (z:ℂ) : ContinuousAt (twist z) x := by
  have hpow : ContinuousAt (fun y:ℝ=>(y:ℂ)^z) x :=
    (continuousAt_cpow_const (a:=(x:ℂ)) (b:=z) (Or.inl hx)).comp Complex.continuous_ofReal.continuousAt
  have hb : ContinuousAt base x := by
    unfold base
    exact (continuousAt_const.add Complex.continuous_ofReal.continuousAt).inv₀ (by
      intro he; have hh:=congrArg Complex.re he; simp at hh; linarith)
  exact hpow.mul hb

theorem first_lemma {η:ℝ} (hη:0<η) (hη1:η≤1/16) {z:ℂ} (hz:z.re=2*η) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫ y:ℝ,
      Complex.Gamma ((1/2+η:ℝ)+(y:ℂ)*I)*Complex.Gamma (1+z-((1/2+η:ℝ)+(y:ℂ)*I))*
      Complex.Gamma (1-((1/2+η:ℝ)+(y:ℂ)*I))*Complex.Gamma (((1/2+η:ℝ)+(y:ℂ)*I)-z))=
      Complex.Gamma (1+z)*Complex.Gamma (1-z) := by
  let σ:ℝ:=1/2+η
  have hσ0:0<σ:=by dsimp [σ]; linarith
  have hσ1:σ<1:=by dsimp [σ]; linarith
  have htR (y:ℝ) : ((((1-σ:ℝ):ℂ)+(y:ℂ)*I)+z).re=σ := by
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,hz]
    dsimp [σ]
    ring
  have hG : VerticalIntegrable (mellin (twist z)) (1-σ) := by
    have hi:=GouGammaPairIntegrable.gamma_pair (show 1/8≤σ by dsimp [σ]; linarith)
      (show σ≤7/8 by dsimp [σ]; linarith) z.im
    apply hi.congr
    exact Filter.Eventually.of_forall fun y=>by
      dsimp only
      rw [(twist_hasMellin (by rw [htR]; exact hσ0) (by rw [htR]; exact hσ1)).2]
      have he : (((1-σ:ℝ):ℂ)+(y:ℂ)*I)+z=(σ:ℂ)+((y+z.im:ℝ):ℂ)*I := by
        apply Complex.ext
        · rw [htR]; simp
        · simp
      rw [he]
  have hm:=GouMellinPairing.pairing σ base (twist z)
    (base_hasMellin (by simpa using hσ0) (by simpa using hσ1)).1
    (twist_hasMellin (by simpa using (show 0<1-σ+z.re by rw [hz]; dsimp [σ]; linarith))
      (by simpa using (show 1-σ+z.re<1 by rw [hz]; dsimp [σ]; linarith))).1 hG
    (fun x hx=>twist_continuous hx z)
  have hL (y:ℝ) : mellin base ((σ:ℂ)+(y:ℂ)*I)*mellin (twist z) (1-((σ:ℂ)+(y:ℂ)*I))=
      Complex.Gamma ((σ:ℂ)+(y:ℂ)*I)*Complex.Gamma (1+z-((σ:ℂ)+(y:ℂ)*I))*
      Complex.Gamma (1-((σ:ℂ)+(y:ℂ)*I))*Complex.Gamma (((σ:ℂ)+(y:ℂ)*I)-z) := by
    rw [(base_hasMellin (by simpa using hσ0) (by simpa using hσ1)).2,
      (twist_hasMellin (by simp; rw [hz]; dsimp [σ]; linarith) (by simp; rw [hz]; dsimp [σ]; linarith)).2]
    rw [show 1-((σ:ℂ)+(y:ℂ)*I)+z=1+z-((σ:ℂ)+(y:ℂ)*I) by ring,
      show 1-(1+z-((σ:ℂ)+(y:ℂ)*I))=((σ:ℂ)+(y:ℂ)*I)-z by ring]
    ring
  simp_rw [hL] at hm
  have hR : (∫ x:ℝ in Ioi 0,base x*twist z x)=Complex.Gamma (1+z)*Complex.Gamma (1-z) := by
    have he : (fun x:ℝ=>base x*twist z x)=GouBetaIoi.integrand (1+z) 2 := by
      funext x
      simp only [base,twist,GouBetaIoi.integrand,add_sub_cancel_left]
      rw [Complex.cpow_neg,Complex.cpow_ofNat,← inv_pow]
      ring
    rw [he,GouBetaIoi.beta_eq_gamma (by simp; rw [hz]; linarith) (by simp; rw [hz]; linarith)]
    rw [show 2-(1+z)=1-z by ring]
    norm_num [Complex.Gamma_add_one]
  exact hm.trans hR


theorem weighted_mellin_barnes {η:ℝ} (hη:0<η) (hη1:η≤1/16) {z:ℂ} (hz:z.re=2*η) :
    ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,
      GouDoubleMellin.doubleMellin ((1/2+η:ℝ)+(y:ℂ)*I) (1+z-((1/2+η:ℝ)+(y:ℂ)*I))*
      Complex.Gamma (1-((1/2+η:ℝ)+(y:ℂ)*I))*Complex.Gamma (((1/2+η:ℝ)+(y:ℂ)*I)-z)/Complex.Gamma (1-z))=
      Complex.Gamma (1+z)*GouMellinUniform.mixing (1+z) := by
  let σ:ℝ:=1/2+η
  have hG1:Complex.Gamma (1-z)≠0:=Complex.Gamma_ne_zero_of_re_pos (by simp; rw [hz]; linarith)
  have he (y:ℝ) :
      GouDoubleMellin.doubleMellin ((σ:ℂ)+(y:ℂ)*I) (1+z-((σ:ℂ)+(y:ℂ)*I))*
      Complex.Gamma (1-((σ:ℂ)+(y:ℂ)*I))*Complex.Gamma (((σ:ℂ)+(y:ℂ)*I)-z)/Complex.Gamma (1-z)=
      (Complex.Gamma ((σ:ℂ)+(y:ℂ)*I)*Complex.Gamma (1+z-((σ:ℂ)+(y:ℂ)*I))*
      Complex.Gamma (1-((σ:ℂ)+(y:ℂ)*I))*Complex.Gamma (((σ:ℂ)+(y:ℂ)*I)-z))*
      (GouMellinUniform.mixing (1+z)/Complex.Gamma (1-z)) := by
    rw [GouMellinUniform.doubleMellin_eq_mixing (by simp; dsimp [σ]; linarith)
      (by simp; rw [hz]; dsimp [σ]; linarith)]
    rw [show ((σ:ℂ)+(y:ℂ)*I)+(1+z-((σ:ℂ)+(y:ℂ)*I))=1+z by ring]
    ring
  change ((1/(2*Real.pi):ℝ):ℂ)*(∫y:ℝ,
      GouDoubleMellin.doubleMellin ((σ:ℂ)+(y:ℂ)*I) (1+z-((σ:ℂ)+(y:ℂ)*I))*
      Complex.Gamma (1-((σ:ℂ)+(y:ℂ)*I))*Complex.Gamma (((σ:ℂ)+(y:ℂ)*I)-z)/Complex.Gamma (1-z))=_
  simp_rw [he]
  rw [integral_mul_const,← mul_assoc,first_lemma hη hη1 hz]
  field_simp


end
end GouBarnes
