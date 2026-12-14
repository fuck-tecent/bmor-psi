import Conjectures.Tfc.Tf047.Positive
import Conjectures.Tfc.Tf047.NormWeights
import Conjectures.Tfc.Tf047.Data

/- The normalization of §2 of 014-uniform-high-q-t0 follows by the
   covariance of the original equation and its two mass identities. -/
namespace TF47
open TfcTf000 TfcTf000.AlphaZero MeasureTheory

lemma normLaw {a : Parameters} {v : Profile a.N} (hv : IsGroundState a v)
    (hpos : ∀ x, 0 < v x)
    (he : ∀ x, potential a v x = v x^(2-a.p)+v x^(a.q-a.p)) (x : Space a.N) :
    let w := normalizedProfile a v
    let ρ := absPow a.p w
    Integrable (fun y => rieszKernel a.N a.alpha (x-y)*ρ y) volume ∧
    (∫ y, rieszKernel a.N a.alpha (x-y)*ρ y) =
    interaction a w * g (2/a.p) (a.q/a.p) (massExponent a/a.p) (ρ x) := by
  intro w ρ
  have h := hv.isAdmissible
  have hf := hv.isSolution.1
  have hn := hv.isSolution.2.2.1
  let c := normalizingAmplitude a v
  let l := normalizingRadius a v
  have hc : 0 < c := normalizingAmplitude_pos h hf hn
  have hl : 0 < l := normalizingRadius_pos h hf hn
  have hpot : potential a w x =
      c^a.p * (l⁻¹^a.alpha * ((v (l • x))^(2-a.p)+(v (l • x))^(a.q-a.p))) := by
    unfold w normalizedProfile
    rw [P2Mass.potential_amplitude a _ hc.le, potential_dilate _ _ (inv_pos.mpr hl),inv_inv,he]
  constructor
  · by_contra hi
    have hz : potential a w x = 0 := integral_undef hi
    have hx := hpos (l • x)
    exact (ne_of_gt (by rw [hpot]; positivity : 0 < potential a w x)) hz
  · change potential a w x = _
    have hw : ρ x = (c*v (l • x))^a.p := by
      unfold ρ absPow w
      rw [normalizedProfile_apply,abs_of_pos (mul_pos hc (hpos _))]
    rw [hpot,hw,g]
    unfold w normalizedProfile
    rw [interaction_amplitude _ _ hc,interaction_dilate _ _ (inv_pos.mpr hl)]
    exact scale_euler h.p_pos (hpos _) (hf.massL2_pos hn) (P2Mass.localLq_pos hf h.q_pos hn)
      hc hl (weight_eq hv).1 (weight_eq hv).2 (normalizingRadius_root h hf hn)
      (normalizingAmplitude_root h hf hn)

end TF47
