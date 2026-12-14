import Conjectures.Tfc.Tf039.CriticalProfileDensityGauge
import Conjectures.Tfc.Tf039.CriticalProfileConcentration
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero Filter Topology
variable {N : ℕ} {p α : ℝ} {f g : Profile N}

lemma liftSub (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    massL2 (g-f) = massL2 g + massL2 f - 2*l2Pairing g f := by
  rw [massL2_sub_eq_error_pairing hg hf]
  have hgf : Integrable (fun x => g x * f x) (lebesgue N) := hg.integrable_mul hf
  have hff : Integrable (fun x => f x * f x) (lebesgue N) := hf.integrable_mul hf
  have e : l2Pairing (g-f) f = l2Pairing g f - massL2 f := by
    simp only [l2Pairing,Pi.sub_apply,sub_mul,integral_sub hgf hff,massL2,pow_two,abs_mul_abs_self]
  rw [e]; ring

lemma liftPairCS (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    |l2Pairing g f| ≤ Real.sqrt (massL2 g)*Real.sqrt (massL2 f) := by
  simpa only [Real.sqrt_eq_rpow,l2Pairing,crossCorrelation,sub_zero] using
    crossCorrelation_abs_le hg hf (0:Space N)

lemma liftDilate (hN : 1 ≤ N) (hf : MemLp f 2 (lebesgue N)) (hr : CenteredRadial f)
    (hm : massL2 f = 1) {d : ℝ} (hd : 0<d) :
    massL2 (dilate d f - f) ≤ |d^N - 1| := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨u,hu,hn,he⟩ := hr
  have hm' := memLp_dilate hf hd
  rw [liftSub hf hm',massL2_dilate f hd,hm,mul_one]
  have hz : ∀ᵐ x ∂lebesgue N, 0 ≤ f x ∧ 0 ≤ dilate d f x ∧
      (1 ≤ d → f x ≤ dilate d f x) ∧ (d ≤ 1 → dilate d f x ≤ f x) := by
    have he' := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (inv_ne_zero hd.ne')).ae he
    filter_upwards [he,he',(volume : Measure (Space N)).ae_ne 0] with x hx hy h0
    have h1 := norm_pos_iff.mpr h0
    have h2 := smul_ne_zero (inv_ne_zero hd.ne') h0
    change f (d⁻¹ • x) = OriginalRearrangement.radialRepresentative u (d⁻¹ • x) at hy
    simp only [dilate,hx,hy,OriginalRearrangement.radialRepresentative,ite_eq_right h0,
      ite_eq_right h2,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    have h3 := mul_pos (inv_pos.mpr hd) h1
    exact ⟨hn _ h1,hn _ h3,fun h=>hu h3 h1 (mul_le_of_le_one_left h1.le (inv_le_one_of_one_le₀ h)),
      fun h=>hu h1 h3 (le_mul_of_one_le_left h1.le ((one_le_inv₀ hd).mpr h))⟩
  have hgf : Integrable (fun x=>dilate d f x * f x) (lebesgue N) := hm'.integrable_mul hf
  rcases le_total 1 d with h|h
  · have hl : massL2 f ≤ l2Pairing (dilate d f) f := by
      simp only [massL2,pow_two,abs_mul_abs_self]
      apply integral_mono_ae (hf.integrable_mul hf) hgf
      filter_upwards [hz] with x e using mul_le_mul_of_nonneg_right (e.2.2.1 h) e.1
    linarith only [hl,hm, le_abs_self (d^N-1)]
  · have hl : massL2 (dilate d f) ≤ l2Pairing (dilate d f) f := by
      simp only [massL2,pow_two,abs_mul_abs_self]
      apply integral_mono_ae (hm'.integrable_mul hm') hgf
      filter_upwards [hz] with x e using mul_le_mul_of_nonneg_left (e.2.2.2 h) e.2.1
    rw [massL2_dilate f hd,hm,mul_one] at hl
    linarith only [hl,neg_le_abs (d^N-1)]

lemma liftFormula (hp : 0<p) (hg : NonnegativeAE g) {A d : ℝ}
    (hA : A=normalizingAmplitude (zeroParameters N p (2*p) α) (densityRoot p g))
    (hd : d=normalizingRadius (zeroParameters N p (2*p) α) (densityRoot p g))
    (hd' : 0<d) (hA' : 0<A) :
    l2Pairing (densityGauge p α g) f = A^p * ((d⁻¹)^N * l2Pairing g (dilate d f)) := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hd'.ne').ae
    (densityRoot_density_ae hp hg)
  have he : (d⁻¹)^N * l2Pairing g (dilate d f) =
      ∫ x, g (d • x) * f x ∂lebesgue N := by
    simpa only [inv_inv,finrank_euclideanSpace_fin,l2Pairing,lebesgue,dilate,inv_smul_smul₀ hd'.ne',smul_eq_mul] using
      (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
        (fun x => g x * dilate d f x) (inv_pos.mpr hd').le).symm
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  change |normalizingAmplitude (zeroParameters N p (2*p) α) (densityRoot p g) *
    densityRoot p g ((normalizingRadius (zeroParameters N p (2*p) α) (densityRoot p g))⁻¹⁻¹ • x)|^p *
    f x = A^p*(g (d • x)*f x)
  change |densityRoot p g (d • x)|^p = g (d • x) at hx
  rw [←hA,←hd,inv_inv,abs_mul,abs_of_pos hA',Real.mul_rpow hA'.le (abs_nonneg _),hx,mul_assoc]
end TF45
