import Conjectures.Tfc.Tf080.SmallWinner
import Conjectures.Tfc.Tf080.SmallEuler
import Conjectures.Tfc.Tf080.SmallPairForm
import Conjectures.Tfc.Tf080.SmallPairNormalize

open MeasureTheory Filter Topology Set Tf086LocalProof
open DotSpherical TF082 TF086compact
namespace TF085

theorem compare {τ : ℝ} (f g : Winner τ) (sf : Single τ f.f f.r)
    (sg : Single τ g.f g.r) (hne : ¬ f.f =ᵐ[volume] g.f) :
    let V := secPot mellinConst (physicalValue τ f.f) τ (logs f.r) (logs g.r)
    ∃ (h : ℝ → ℝ) (δ : ℝ), MemLp h 2 volume ∧ (∫ t, (h t)^2) = 1 ∧
      Integrable (E h) ν ∧ Integrable (fun t => V t * (h t)^2) volume ∧
      (∫ z, E h z ∂ν) + (∫ t, V t * (h t)^2) ≤ 0 ∧ 0 < δ ∧
      ∀ t, ampl f.r t - ampl g.r t = δ * h t := by
  obtain ⟨hi,hj⟩ := euler_diff ((TF086transfer.adm_iff _).mp f.valid)
    ((TF086transfer.adm_iff _).mp g.valid) f.original g.original (physicalValue_eq f.valid τ)
  obtain ⟨hh,hz,he,hv,ht⟩ := pair_form f.valid.1 g.valid.1 f.rep g.rep f.dec g.dec
    sf.pos sg.pos hi hj
  exact pairNormalize hh (fun h => hne (hz h)) he hv ht

end TF085
