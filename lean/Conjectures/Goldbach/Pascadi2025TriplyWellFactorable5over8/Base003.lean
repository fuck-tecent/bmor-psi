import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base001
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchDispIntegral

-- Fixed-residue adaptation of Scales.
open Filter Real TwinSwitch.Disp DistributionSwitch

namespace Pascal
noncomputable section

structure Scales (η : ℝ) (P X M N Q R S : ℕ) : Prop where
  Mpos : 0 < M
  Npos : 0 < N
  Qpos : 0 < Q
  Rpos : 0 < R
  Spos : 0 < S
  lower : (X:ℝ)^(59/1000:ℝ) ≤ N
  upper : (N:ℝ) ≤ (X:ℝ)^(3/8:ℝ)
  product : M*N ≤ X
  close : (X:ℝ)/log X^P ≤ (M:ℝ)*N
  Qle : (Q:ℝ) ≤ (X:ℝ)^(log (N:ℝ)/log (X:ℝ)-η/4)
  Rle : (R:ℝ) ≤ (X:ℝ)^(3/8-log (N:ℝ)/log (X:ℝ))
  Sle : (S:ℝ) ≤ (X:ℝ)^(1/4-η/2)
  high : (X:ℝ)^(1/2-η/10^8) ≤ ((8*Q*R*S:ℕ):ℝ)
  bulk : 4*(R*S) ≤ X

def ShiftPower (a P : ℕ) (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {M N Q R S L : ℕ}, Scales η P X M N Q R S →
      1 ≤ L → (L:ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M →
      ∀ (σ : ℕ → ℂ) (D ω : ℝ), 0 ≤ D →
      (∀ s ∈ Finset.Icc S (2*S), σ s ≠ 0 → Odd s) →
      (∀ s ∈ Finset.Icc S (2*S), ‖σ s‖ ≤ D) →
      |ω| *(L:ℝ) ≤ 12*dispY X (η/100) →
      shiftFour a N Q R S (positiveFreq L) σ (positiveFreqWeight L ω) ≤
        C*D^2*(N:ℝ)^2*R^2*S^3*(X:ℝ)^(-((η/100)/10))

end
end Pascal
