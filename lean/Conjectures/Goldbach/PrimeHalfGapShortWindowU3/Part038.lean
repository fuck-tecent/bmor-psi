import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReduction
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part037

/- MRTSmall.  -/
section
namespace MrtTt2018

theorem cutSmall3_proved :
    ∀ η : ℝ, 0 < η → ∀ M : ℕ, 5 ≤ M →
      ∃ w : ℕ, 2 ≤ w ∧
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧
          ∀ H : ℕ, H₀ ≤ H →
            ∀ (P : ℕ) [NeZero P], P.Prime → M * H < P → P ≤ 2 * M * H →
              ∀ b : ℕ, b < primorialW w → Nat.Coprime b (primorialW w) →
                CutSmall3 P (wTrickedDiffOnZMod w b H P) η :=
  cutSmall3_of_inputs gtNuLinearForms4_proved
    (u3InverseBohrProp_of_sharp u3InverseBohrSharp_proved)
    lambdaQU3Small_proved lambda_sub_lambdaQ_orthog_locQuad

end MrtTt2018
end
