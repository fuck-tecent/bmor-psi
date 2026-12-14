import Conjectures.Tfc.Route256.RadialRepresentative
import Conjectures.Tfc.Route256.RadialSelection
import Conjectures.Tfc.Route256.DensityInteraction
namespace GroundTilt
open TfcRoute251 TfcTf000 OriginalRearrangement MeasureTheory Set RedRadius
def compactApprox := ∀ rho : X3 → ℝ, NonnegativeAE rho → MemLp rho (ENNReal.ofReal (4/3)) volume →
    MemLp rho (ENNReal.ofReal (8/3)) volume →
    Integrable (AlphaZero.pairIntegrand (rieszKernel 3 1) rho rho) ((lebesgue 3).prod (lebesgue 3)) →
    ∀ ε : ℝ, 0 < ε → ∃ (f : X3 → ℝ) (K : NNReal) (B R : ℝ), 0 ≤ R ∧ LipschitzWith K f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ B) ∧ (∀ x, R < ‖x‖ → f x = 0) ∧
      dist (localLq (4/3) f) (localLq (4/3) rho) < ε ∧ dist (localLq (8/3) f) (localLq (8/3) rho) < ε ∧
      dist (AlphaZero.pairEnergy (rieszKernel 3 1) f f) (AlphaZero.pairEnergy (rieszKernel 3 1) rho rho) < ε
def compactSchwarz := ∀ (f : X3 → ℝ) (K : NNReal) (B R : ℝ), 0 ≤ R → LipschitzWith K f →
    (∀ x, 0 ≤ f x ∧ f x ≤ B) → (∀ x, R < ‖x‖ → f x = 0) →
    ∃ v, IsSymmetricDecreasingRearrangement f v ∧ MemLp v (ENNReal.ofReal (4/3)) volume ∧
      MemLp v (ENNReal.ofReal (8/3)) volume ∧ localLq (4/3) v = localLq (4/3) f ∧
      localLq (8/3) v = localLq (8/3) f ∧
      AlphaZero.pairEnergy (rieszKernel 3 1) f f ≤ AlphaZero.pairEnergy (rieszKernel 3 1) v v
theorem radial_approx_of_interfaces (haTest : compactApprox) (hSchwarz : compactSchwarz) : radialApprox := by
  intro w hw ε hε
  let rho := density w
  have hpos (x : X3) : 0 ≤ rho x := Real.rpow_nonneg (abs_nonneg _) _
  have h1 : MemLp rho (ENNReal.ofReal (4/3)) volume := by
    apply density_Lp (by norm_num : (0:ℝ)<4/3)
    norm_num; exact hw.1
  have h2 : MemLp rho (ENNReal.ofReal (8/3)) volume := by
    apply density_Lp (by norm_num : (0:ℝ)<8/3)
    norm_num; exact hw.2.1
  have hi := source_pair_integrable (density_mem hw.1 hw.2.1)
  obtain ⟨f,K,B,R,hR,hL,hB,hs,ha,hb,he⟩ := haTest rho (ae_of_all _ hpos) h1 h2 hi ε hε
  obtain ⟨v,rep,mv1,mv2,c1,c2,comp⟩ := hSchwarz f K B R hR hL hB hs
  obtain ⟨k,hk,hek⟩ := representative rep
  have rr1 : MemLp (rootProfile v) 2 volume := by
    have h := root_Lp (f := v) rep.target_nonnegative (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h mv1
  have rr2 : MemLp (rootProfile v) (ENNReal.ofReal 4) volume := by
    apply root_Lp rep.target_nonnegative (by norm_num)
    convert mv2 using 1 <;> norm_num
  refine ⟨k,hk,⟨rr1.ae_eq hek.symm,rr2.ae_eq hek.symm⟩,?_,?_⟩
  · rw [ae_cost hek,root_cost rep.target_nonnegative,source_cost w,c1,c2]
    rw [Real.dist_eq] at ha hb
    exact by dsimp only [rho] at ha hb; linarith [(abs_lt.mp ha).2,(abs_lt.mp hb).2]
  · have hv := pair_energy_eq (density_mem rr1 rr2)
    rw [density_root rep.target_nonnegative] at hv
    rw [ae_interaction hek,density_pair (rootProfile v),density_root rep.target_nonnegative,hv,density_pair w,pair_energy_eq (density_mem hw.1 hw.2.1)]
    change AlphaZero.pairEnergy (rieszKernel 3 1) rho rho - ε ≤ AlphaZero.pairEnergy (rieszKernel 3 1) v v
    rw [Real.dist_eq] at he
    linarith [(abs_lt.mp he).1]
end GroundTilt
